import HallKernel.EighteenCore

/-! # The eighteen-point core is refuted: a replay of its LRAT proof in the kernel

`load_lrat` declares the clauses and the hints of `eighteen/core.lrat` (SHA-256
`4eb898f909ca4468e70d9db18f649d7352bba4dc38d447289987bfc6e7ba22f5`) as constants, and the
kernel evaluates the checker of `HallKernel.Lrat` on all 15,782 derived clauses. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

load_lrat EighteenCore "../eighteen/core.cnf" "../eighteen/core.lrat" chunk 5000

theorem eighteen_refuted : EighteenCore.Refuted := EighteenCore.unsat

end Erdos810.HallKernel

#print axioms Erdos810.HallKernel.eighteen_refuted
