import Kernel.Proofs.ProcRecoveryScanAdvance
import Kernel.Proofs.ProcRecoveryScanDispatch

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {s src info : Addr} {x : View} {n : BitVec 16} {i : Nat}

theorem skipRow (h : Head s src info n i x) (hi : i < n.toNat) (small : n.toNat ≤ 16)
    (noDyn : phType x.ram (phAt i) ≠ 2) (noInterp : phType x.ram (phAt i) ≠ 3)
    (skip : phType x.ram (phAt i) ≠ 1) :
    Cert 18 x (fun y => successor s src info n i y ∧ y.ram = x.ram) := by
  refine (dispatch h (by omega) noDyn noInterp).bind (m := 10) fun y a => ?_
  have b : Bottom s src info n i false y :=
    ⟨a.toCursor,by rw [a.ip,ite_eq_right skip],a.dest,by rw [a.status]; decide⟩
  exact (advance b hi small).weaken fun _ r => ⟨r.1,r.2.trans a.mem⟩

theorem rejectRow (h : Head s src info n i x) (hi : i < 16)
    (badType : phType x.ram (phAt i) = 2 ∨ phType x.ram (phAt i) = 3) :
    Cert 9 x (fun y => End s info true y ∧ y.ram = x.ram) := by
  refine (reject h hi badType).bind (m := 2) fun y a => ?_
  have b : Bottom s src info n i true y :=
    ⟨a.toCursor,a.ip,a.dest,by rw [a.status]; decide⟩
  exact (fail b).weaken fun _ r => ⟨r.1,r.2.trans a.mem⟩

end Kernel.Proofs.Direct.ProcRecovery.Scan
