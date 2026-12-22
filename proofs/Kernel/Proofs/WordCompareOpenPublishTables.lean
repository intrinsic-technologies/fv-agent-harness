import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.WordCompareOpenPublish

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Linked
open Kernel.Proofs.KernelObjects.Ramfs (SecretInv)
open Direct.FsRun (linked_slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {p : Fin 16} {d : Fin 32} {j : Fin 128} {x y : View}

theorem slot_install (m : Ram) (c : Fin 16) (d : Fin 32) (v : BitVec 16)
    (bound : v.toNat ≤ 128) :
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
      exact bound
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

theorem tables (m : Ram) (p : Fin 16) (d : Fin 32) (j : Fin 128) (flags : Addr) :
    PreservesTables m (update m p d j flags) := by
  unfold update
  rw [← linked_slot p d]
  exact PreservesTables.trans (slot_install m p d (number j) (by rw [number_nat]; omega))
    (flag_store _ p d _)

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish
