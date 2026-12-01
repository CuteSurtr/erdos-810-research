import HallKernel.SixteenCore

/-! # The sixteen-point core is refuted: a replay of its LRAT proof in the kernel

`load_lrat` declares the clauses and the hints of `sixteen/core.lrat` (SHA-256
`da4f2cb108bc8b65c59ef66a337321af249fe197b9d63f41a0da4fea22085cf2`) as constants, and the
kernel evaluates the checker of `HallKernel.Lrat` on all 11,420 derived clauses. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

load_lrat SixteenCore "../sixteen/core.cnf" "../sixteen/core.lrat" chunk 5000

theorem sixteen_refuted : SixteenCore.Refuted := SixteenCore.unsat

end Erdos810.HallKernel

#print axioms Erdos810.HallKernel.sixteen_refuted
