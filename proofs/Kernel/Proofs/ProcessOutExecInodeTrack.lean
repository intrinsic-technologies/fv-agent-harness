import Kernel.Proofs.ProcessOutExecMapPlan
import Kernel.Proofs.UserCopyExecInode
import Kernel.Proofs.ProcessFilesFollow

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

theorem FTrackExec.tameChecked {callerSlot : Fin 16} {w : InitialWorld} {C : Prop}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
    {n : Nat} {x : View} {Q : View → Prop} (h : FTrackExec w C D J K n x Q) :
    FileTrack (CopyGuard.Entry callerSlot) w C K D J n x Q := by
  have off {y : View} {pc : Addr} (eq : y.pc = pc) (away : ProcessFiles.Before pc) :
      StackCopy.Files.CopySite (CopyGuard.Entry callerSlot) y := by
    rw [← eq] at away
    exact away.2
  induction h with
  | done p => exact .done p
  | issue site skip away mx eq g st _ ih =>
    exact .issue site eq g st ⟨⟨tame_of_logged skip mx,.inl away.1⟩,off eq away⟩ ih
  | memory site pub _ slot svc skip away mx eq g log st _ ih =>
    exact .memory site pub slot svc eq g log st ⟨⟨tame_of_logged skip mx,.inl away.1⟩,off eq away⟩ ih

end Kernel.Proofs.Direct.SlotModel.HighCert

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

copy_replay Kernel.Proofs.ProcessOutExecTrack [
  Kernel.Proofs.Direct.SlotModel.StackCopy.markTrack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markTrack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markStack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.bind => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.bind,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.issue => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.issue,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.done => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.done,
  Kernel.Proofs.Direct.SlotModel.StackCopy.awayEntries => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.awayEntries,
  Kernel.Proofs.Direct.SlotModel.StackCopy.CopySite => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.CopySite,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issue => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issue,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.done => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.bind => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.weaken => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memory => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memory,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOp => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOp,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOpX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOpX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issueX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issueX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.iterate => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.iterate,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.ofStack => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.ofStack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.self => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.self,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.atPc => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.atPc,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.keep => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.keep,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.journal_outside => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.journal_outside,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackExec,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.tameChecked => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackExec.tameChecked
] in
  Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.ProcRecovery.Load.inodeTrackS
