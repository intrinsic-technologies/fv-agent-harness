import Kernel.Proofs.FamilyExecPreHandoff
import Kernel.Proofs.FamilyExecPreDispatch

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r t : Ram} {rs : Direct.ProcessRun.Regs}

theorem pushWindow (a n : Nat) (v : Addr) (fr : Frame (Window (a+8) n) m r) :
    Frame (Window a (8+n)) (memStore m (BitVec.ofNat 64 a) v)
      (memStore r (BitVec.ofNat 64 a) v) := by
  intro p hp
  unfold Window at hp
  by_cases lo : a+8 ≤ p.toNat
  · exact fr.storeBoth (BitVec.ofNat 64 a) v p ⟨lo,by omega⟩
  have eq : p = BitVec.ofNat 64 a + BitVec.ofNat 64 (p.toNat-a) := by
    rw [← BitVec.ofNat_add,Nat.add_sub_cancel' hp.1]
    simp
  have hi : p.toNat - a < 64 / 8 := by omega
  rw [eq]
  exact (memStore_getElem?_self_of_le r (BitVec.ofNat 64 a) v (by decide) _ hi).trans
    (memStore_getElem?_self_of_le m (BitVec.ofNat 64 a) v (by decide) _ hi).symm

theorem ExecFrame.rebase (h : ExecFrame rs m r) : ExecFrame rs r r := by
  have ret : Frame (Window 0x123ff18 8) m r := by
    intro p hp
    unfold Window at hp
    exact (h p ⟨by omega,by omega⟩).trans
      (execStack_frame rs m p (by unfold Window; omega))
  have saved : Frame (Window 0x123fee8 0x38) (execStack rs m) (execStack rs r) :=
    pushWindow 0x123fee8 48 rs[3] (pushWindow 0x123fef0 40 rs[12]
      (pushWindow 0x123fef8 32 rs[13] (pushWindow 0x123ff00 24 rs[14]
        (pushWindow 0x123ff08 16 rs[15] (pushWindow 0x123ff10 8 rs[5] ret)))))
  exact fun p hp => (h p hp).trans (saved p hp).symm

theorem ExecFrame.after (h : ExecFrame rs m r) (fr : Frame (Window 0x123fee8 0x38) r t) :
    ExecFrame rs m t := fun p hp => (fr p hp).trans (h p hp)

theorem ExecFrame.words (h : ExecFrame rs m r) (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    SavedFrame rs r := by
  have fr : Frame (Window 0x123fee8 0x38) (execStack rs m) r := h
  have read (a : Addr) (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad r a 64 = memLoad (execStack rs m) a 64 :=
    fr.load ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [read _ (by decide) (by decide)]
  all_goals direct_readback [execStack]
  exact ret

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
