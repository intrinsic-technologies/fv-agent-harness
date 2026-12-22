import Kernel.Proofs.ColdGuardSlotFcntlTransfer
import Kernel.Proofs.KernelTables.RuntimeFdPutTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Prelude
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (slot_nat flag_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem slot_store16 (m : Ram) (c : Fin 16) (d : Fin 32) (v : BitVec 16) (valid : v.toNat ≤ 128) :
    PreservesTables m (memStore m (slotField c d) v) := by
  have hc := c.isLt
  have hd := d.isLt
  have num : (slotField c d).toNat = 0x20d210 + 0x390 * c.val + 0x308 + 4 * d.val :=
    slotField_toNat (by omega)
  have V := storeView m (slotField c d) v (by rw [num]; omega)
  rw [num] at V
  refine preserves_of_view V.present (fun p fd h => ?_) (fun j => .inr ?_) (fun h q hq => ?_)
  · have := p.isLt; have := fd.isLt
    by_cases e : p.val = c.val ∧ fd.val = d.val
    · rw [slotNumber_eq, show slotField p fd = slotField c d by rw [e.1, e.2],
        memLoad_memStore_same _ _ _ (by decide) (by decide)]
      exact valid
    · rw [V.slot p fd (by omega)]; exact h
  · have := j.isLt
    refine ⟨V.field j 4 (by omega) (by omega), V.field j 8 (by omega) (by omega), fun hj => ?_⟩
    rwa [openFile_eq, V.field j 0 (by omega) (by omega)] at hj
  · have := q.isLt
    have e : pipeHeader (memStore m (slotField c d) v) q = pipeHeader m q := by
      simp only [pipeHeader_eq]
      congr 1 <;> exact V.pipe q _ (by omega) (by omega)
    rw [e] at hq ⊢
    exact ⟨(h.pipes q hq).1, (h.pipes q hq).2.1⟩

theorem slot_field (p : Fin 16) {d : Addr} (small : d.toNat < 32) :
    slotAddr (procAddr p) d = slotField p.val d.toNat := by
  have := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [slot_nat p small,slotField_toNat (by omega)]
  all_goals omega

theorem flag_field (p : Fin 16) {d : Addr} (small : d.toNat < 32) :
    Fcntl.flagAddr p d = slotField p.val d.toNat + 2 := by
  have := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [flag_nat p small,slot_field p small,BitVec.toNat_add,slotField_toNat (by omega)]
  all_goals (try simp)
  all_goals omega

theorem install_tables (m : Ram) (p : Fin 16) {d : Addr} (small : d.toNat < 32) (v : BitVec 16)
    (valid : v.toNat ≤ 128) (b : BitVec 8) :
    PreservesTables m (Fcntl.put m p d v b) := by
  unfold Fcntl.put
  rw [flag_field p small,slot_field p small]
  exact PreservesTables.trans (slot_store16 m p ⟨d.toNat,small⟩ v valid)
    (flag_store _ p ⟨d.toNat,small⟩ b)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
