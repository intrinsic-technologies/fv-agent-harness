import Kernel.Proofs.FsRecoveryClear

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (slot_read Balanced points)
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry file_refs)
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {words : Nat} {s bp bx : Addr}

def BelowFiles (a : Addr) := a.toNat < 0x211d60

theorem low_entry (h : Frame BelowFiles m n) (i : Fin 16) (d : Fin 32) :
    Direct.FsRecovery.entry n i d = Direct.FsRecovery.entry m i d := by
  apply h.load
  have := descriptor_nat i d
  exact ⟨by omega,by omega,fun _ _ _ => by unfold BelowFiles; omega⟩

theorem low_handle (h : Frame BelowFiles m n) (i : Fin 16) (d : Fin 32) :
    handle n i d = handle m i d := by
  apply h.load
  have := descriptor_nat i d
  exact ⟨by omega,by omega,fun _ _ _ => by unfold BelowFiles; omega⟩

theorem low_flags (h : Frame BelowFiles m n) (i : Fin 16) (d : Fin 32) :
    flags n i d = flags m i d := by
  apply h.load
  have := descriptor_nat i d
  have := flags_nat i d
  exact ⟨by omega,by omega,fun _ _ _ => by unfold BelowFiles; omega⟩

theorem cleared_other (h : Frame BelowFiles (clear m i d) n) (ne : q ≠ i ∨ f ≠ d) :
    Direct.FsRecovery.entry n q f = Direct.FsRecovery.entry m q f :=
  (low_entry h q f).trans (entry_other (clear_fixed m i d) ne)

theorem points_eq (m : Ram) (j : Fin 128) (i : Fin 16) (d : Fin 32) :
    points m j i d = if (handle m i d).toNat = j.val+1 then 1 else 0 := by
  rw [number_eq,slot_read]
  rfl

theorem balanced_close (bal : Balanced m) (low : Frame BelowFiles (clear m i d) n)
    (delta : ∀ k, (openFile n k).refs + points m k i d = (openFile m k).refs) :
    Balanced n := by
  apply bal.replace i d
  · intro q f ne
    exact (same_entry (cleared_other low ne)).1.symm
  · intro k
    have zero : points n k i d = 0 := by
      rw [points_eq,low_handle low,(clear_zero m i d).1]
      exact ite_eq_right (by change 0 ≠ k.val+1; omega)
    rw [zero,Nat.add_zero,← file_refs,← file_refs]
    exact delta k

theorem balanced_empty (bal : Balanced m) (zero : handle m i d = 0) :
    Balanced (clear m i d) := by
  apply balanced_close bal (Frame.refl _)
  intro k
  rw [same_file (clear_objects m i d),points_eq,zero,
    ite_eq_right (by change 0 ≠ k.val+1; omega),Nat.add_zero]

theorem balanced_put (bal : Balanced m) (slot : (handle m i d).toNat = j.val+1)
    (low : Frame BelowFiles (clear m i d) r) (area : Frame ObjectArea m r)
    (effect : PutEffect r s bp bx j words n) (st : Room s 40) : Balanced n := by
  apply balanced_close bal (low.trans (effect.low st))
  intro k
  rw [points_eq,slot,← same_file area k]
  by_cases hit : k = j
  · subst k
    rw [ite_eq_left rfl]
    exact effect.references st
  · rw [ite_eq_right (by omega),Nat.add_zero,effect.other st hit]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
