import Kernel.Proofs.ProcessFilesMkdirPlan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {i : Fin 16} {rs : Regs} {m : Ram} {u : View}

def Allocated (i : Fin 16) (rs : Regs) (m : Ram) (z u : View) : Prop :=
  ∃ s p b q v, ScratchPrep rs m s ∧ mkdirParentOk s ∧ 0 < p ∧ p < 256 ∧ inoId s p = 0 ∧
    CreatedFrom i rs z s ∧ MkdirCleared s p b ∧ NameRun p 0 (mkdirHeader b.ram p) q ∧
    PathReturn rs (mkdirCode (bump p)) q v ∧ Matches v u

theorem code_zero {p : Nat} (small : p < 256) : mkdirCode (bump p) = 0 := by
  have low : bump p < 256#64 := by
    change (bump p).toNat < 256
    rw [bump,addr_nat (by omega)]
    exact small
  suffices ∀ v : Addr, v < 256#64 → mkdirCode v = 0 from this _ low
  intro v
  unfold mkdirCode
  bv_kernel

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
