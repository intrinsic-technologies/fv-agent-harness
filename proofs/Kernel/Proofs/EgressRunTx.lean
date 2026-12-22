import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

private theorem byte_frames (s : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (v : UInt8) (c : DmaCause) :
    (putByte s a v c).txFrames = s.txFrames := by
  dsimp only [putByte]
  split <;> rfl

theorem field_frames (s : Kernel.Proofs.Checked.Ena.Step cfg m) (a len v : Nat) (c : DmaCause) :
    (putField s a len v c).txFrames = s.txFrames := by
  unfold putField
  induction List.range len generalizing s with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, byte_frames]

theorem completeTx_frames (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ready : Bool) :
    (completeTx s ready).txFrames = s.txFrames := by
  simp only [completeTx]
  split
  · rfl
  · split
    · simp only [withCtrl, byte_frames, field_frames]
    · rfl

end Kernel.Proofs.Direct.EgressRun
