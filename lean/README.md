# Lean 4.33.1 proofs for Erdős problem #810

**Partial results only. Not refereed.** To our knowledge, this repository contains the first public proof that the (7,4) density is at most
1/18, for all triple systems (commit 657e01a3, 20 November 2026). The previous best bound we know of was 2/27, by Gishboliner and Solymosi,
for linear triple systems (arXiv:2606.25931). The 1/18 bound also appears in a later preprint by Wu and Peng (Zenodo, December 2026,
doi:10.5281/zenodo.25067086). The stability rates O(δ) and O(√δ) near 1/18 are also new to our knowledge (commit 2a536269; proved on paper,
not part of these Lean files). For all other results, including the 1/5 bound, novelty has not been confirmed.

Problem #810 is **open**, and nothing here settles it. These files prove upper bounds for the problem and for restricted versions of it.

Notation: `G` has `n` vertices and `e` edges. Its edges are coloured with at most `n` colours, and every 4-cycle gets four different
colours. Every bound below holds for all `n ≥ n₀(ε)`, where `n₀(ε)` is not computed. Small cases are not covered.

| Theorem | File | Statement |
|---|---|---|
| `EndToEnd433.erdos_810_eventually_one_quarter` | `EndToEnd433` | `e ≤ (1/4 + ε)n²` |
| `Erdos810.RealPalette.thm_1_1_ii` | `RealPaletteGeneral` | With at most `Cn` colours, any real `C > 0`: at most `\|A\|\|B\|/2 + εn²` ordered adjacent pairs in `A × B`, and `e ≤ (1/4 + ε)n²` |
| `Erdos810.sevenFourNumber_eventually_one_eighteenth` | `HalfBoundedModel` | A 3-uniform hypergraph on `n` points with no 7 points containing 4 triples has at most `(1/18 + ε)n²` triples |
| `Erdos810.F9.s11B_used` | `F9S11B` | If the colouring is proper and has no 2-coloured 4-edge path or 4-cycle: `e ≤ (1/5 + ε)n²` |
| `Erdos810.F2.cor_6_1_once` | `F2Once` | `e ≤ (3/13 + ε)n² + 2β/n`, where `β` counts 4-edge paths coloured `a, b, a, b` with `a ≠ b` |
| `Erdos810.F6.LU3_used` | `F6LU3` | Proper colourings: `3x² − x/2 − 1/24 ≤ 2W/n³ + ε`, where `x = e/n²` and `W` counts the triangle patterns `WE` defined there |
| `Erdos810.F4.free_colour_preserving` | `F4Main` | If a group of order at least `N₀(δ)` acts freely on `G` and preserves every colour: `e ≤ δn²/2`, for any number of colours |
| `Erdos810.F5.valid_iff_criterion`, `n4_thm_1_3_graph` | `F5Cyc`, `F5Main` | Exact tests for when a cyclic colouring has the required property |

The bounds `7/32` (`F3Used`) and `1/√24` (`F6ThmB`) are weaker steps on the way to `1/5`.

The literature check is not finished.

## Build and audit

A full build needs the `erdos-810-lean` package, which supplies the definitions and Mathlib. **That package is not public yet, so the
files here can be read, but the full build cannot be run without it.**

With a built checkout of that package at commit `534bc36`, and Lean 4.33.1 (`lean` and `leanchecker`) on the path, run:

```
ERDOS810_LEAN=/path/to/erdos-810-lean ./build.sh /path/to/empty/output/directory
```

The script compiles the modules in `order.txt`, replays each one with `leanchecker`, and fails if any constant depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`. It uses the compiled Mathlib and `erdos-810-lean` files as they are and does not
rebuild them. The imported `Erdos810` module states open problems with `sorry`; the audit confirms that no proof here depends on them.

Section and lemma numbers in the comments refer to unpublished working notes.
