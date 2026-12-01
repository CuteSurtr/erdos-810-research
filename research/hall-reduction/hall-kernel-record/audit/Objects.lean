import Lake

/-!
# Do the compiled files of a package belong to its current sources?

Usage:  lean --run Objects.lean PACKAGE MODULES.tsv OBJECTS.tsv

`PACKAGE` is the package folder; the compiled files and the Lake traces are read from
`PACKAGE/.lake/build/lib/lean`. `MODULES.tsv` has one line for each compiled module: its name
and the path of its source below `PACKAGE`, or `-` if there is no source file. `OBJECTS.tsv`
gets one line for each of them, with the columns module and state. The state is `current` or a
list of

  no source                  there is no source file for this module
  no trace                   there is no Lake trace for this module
  source changed             the trace has another hash of the source
  compiled file changed      the trace has another hash of the compiled file
  import changed: M          the module was compiled against another compiled file of M
  imports of M changed       it was compiled when M had other imports below it
  data file changed: F       the data file F (`needs` in the lakefile) has changed

The comparison uses the 64-bit hashes that Lake 4.24 writes into the traces. The sources, the
data files and the compiled files are hashed again; file times are not used. Only the imports
that have a compiled file in the same package are compared, so this says nothing about the
compiled files of other packages (Mathlib).
-/

open Lean System

namespace ObjectCheck

/-- The entries `[caption, value]` of a list in a trace. -/
def entries : Json → Array (String × Json)
  | .arr xs => xs.filterMap fun x => match x with
      | .arr #[.str c, v] => some (c, v)
      | _ => none
  | _ => #[]

def entry? (j : Json) (caption : String) : Option Json :=
  (entries j).findSome? fun (c, v) => if c == caption then some v else none

def hash? : Json → Option Lake.Hash
  | .str s => Lake.Hash.ofString? s
  | _ => none

def mix (a b : Lake.Hash) : Lake.Hash := Lake.Hash.mix a b

structure Trace where
  source : Option (String × Lake.Hash)
  object : Option Lake.Hash
  /-- What the trace records for the imports, in order. -/
  imports : Array (String × Lake.Hash)
  data : Array (String × Lake.Hash)

/-- What a module that imports this one records as its transitive imports. -/
def Trace.below (t : Trace) : Lake.Hash := t.imports.foldl (fun h (_, k) => mix h k) Lake.Hash.nil

def leaves (j : Json) : Array (String × Lake.Hash) :=
  (entries j).filterMap fun (c, v) => (hash? v).map fun h => (c, h)

def readTrace (file : FilePath) (module : String) : IO (Option Trace) := do
  unless ← file.pathExists do return none
  let .ok j := Json.parse (← IO.FS.readFile file) | return none
  let .ok inputs := j.getObjVal? "inputs" | return none
  let outputs := (j.getObjVal? "outputs").toOption.getD .null
  let object := match outputs.getObjVal? "o" with
    | .ok (.arr xs) => xs[0]? >>= hash?
    | .ok v => hash? v
    | _ => none
  let deps := (entry? inputs s!"{module}:deps" >>= fun d => entry? d "deps").getD .null
  let extra := (entries deps).findSome? fun (c, v) => if c.endsWith ":extraDep" then some v else none
  return some {
    source := (leaves inputs).find? (·.1.endsWith ".lean")
    object
    imports := leaves ((entry? deps "imports").getD .null)
    data := (leaves (extra.getD .null)).filter (·.1.startsWith "/") }

def modulePath (root : FilePath) (module ext : String) : FilePath :=
  root / (System.mkFilePath (module.splitOn ".")).toString.append s!".{ext}"

end ObjectCheck

open ObjectCheck in
def main (args : List String) : IO UInt32 := do
  let [package, list, out] := args
    | IO.eprintln "usage: lean --run Objects.lean PACKAGE MODULES.tsv OBJECTS.tsv"; return 2
  let root := FilePath.mk package
  let lib := root / ".lake" / "build" / "lib" / "lean"
  let mut objects : Std.HashMap String (Option Lake.Hash) := {}
  let mut traces : Std.HashMap String (Option Trace) := {}
  let mut rows : Array String := #["module\tstate"]
  for line in ← IO.FS.lines list do
    let [module, source] := line.splitOn "\t" | continue
    let mut bad : Array String := #[]
    if source == "-" then bad := bad.push "no source"
    match ← readTrace (modulePath lib module "trace") module with
    | none => bad := bad.push "no trace"
    | some t =>
      if source != "-" then
        let now ← Lake.computeTextFileHash (root / source)
        unless (t.source.map (·.2)) == some now do bad := bad.push "source changed"
      unless t.object == some (← Lake.computeBinFileHash (modulePath lib module "olean")) do
        bad := bad.push "compiled file changed"
      for (caption, recorded) in t.imports do
        let direct := caption.endsWith ":importAllArts"
        let m := if direct then caption.dropRight ":importAllArts".length
          else (caption.splitOn " ").headD ""
        unless objects.contains m do
          let file := modulePath lib m "olean"
          let h ← if ← file.pathExists then some <$> Lake.computeBinFileHash file else pure none
          objects := objects.insert m h
          traces := traces.insert m (← readTrace (modulePath lib m "trace") m)
        let some h := objects.getD m none | continue
        if direct then
          unless recorded == mix Lake.Hash.nil h do bad := bad.push s!"import changed: {m}"
        else
          unless (traces.getD m none).map (·.below) == some recorded do
            bad := bad.push s!"imports of {m} changed"
      for (path, recorded) in t.data do
        -- the path below the package, if the package was moved after the build
        let old := ((t.source.map (·.1)).getD "").dropRight source.length
        let file := if source != "-" && path.startsWith old then root / (path.drop old.length)
          else FilePath.mk path
        let same ← if ← file.pathExists then
            pure ((← Lake.computeTextFileHash file) == recorded ||
              (← Lake.computeBinFileHash file) == recorded)
          else pure false
        unless same do bad := bad.push s!"data file changed: {file.fileName.getD ""}"
    rows := rows.push s!"{module}\t{if bad.isEmpty then "current" else "; ".intercalate bad.toList}"
  IO.FS.writeFile out ("\n".intercalate rows.toList ++ "\n")
  return 0
