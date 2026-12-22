import Kernel.Proofs.ProcessFilesWriteLeafTransfer
import Kernel.Proofs.ProcessFilesWriteLeafSplice

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World

ramfs_expand allocateExact
ramfs_expand finishExact
ramfs_expand gapExact
ramfs_expand exactWrite
tamex_read SlotModel.RamfsWrite.Expanded.allocateExact
tamex_read SlotModel.RamfsWrite.Expanded.finishExact
tamex_read SlotModel.RamfsWrite.Expanded.gapExact
tamex_read SlotModel.RamfsWrite.Expanded.exactWrite

theorem exactWriteX {w : InitialWorld} (hw : valid w) (C : Prop)
    (s : Addr) (i : Nat) (m : Ram) (off len : Addr) (bound : len.toNat ≤ 4096) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ ∀ x, Start w s i m off len x →
      HighCert.ATrackX w C SysTransition.PhysKeep (fun _ => False) (HighCopy.PoolLog w) n x
        (Recorded w x s i m v) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Expanded.exactWrite
    hw (physAway w) C s i m off len bound

tames_read SlotModel.RamfsWrite.exactWriteX
copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.exactWriteX
end Kernel.Proofs.Direct.SlotModel.RamfsWrite

copy_replay Kernel.Proofs.FileReplay [
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.toP => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.toP,
  Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInUS => Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.fileIn,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markTrack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markTrack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markStack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.rec => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.rec,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.bind => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.bind,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.issue => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.issue,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.done => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.done,
  Kernel.Proofs.Direct.SlotModel.StackCopy.awayEntries => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.awayEntries,
  Kernel.Proofs.Direct.SlotModel.StackCopy.CopySite => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.CopySite,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issue => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issue,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.done => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.rec => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.rec,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.original => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.original,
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
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.journal_outside => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.journal_outside
] in
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.exactWriteX

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open SlotModel.DwordCompare.Write

def RecordedAt (w : InitialWorld) (s : Addr) : Report := fun x o v y z =>
  SlotModel.RamfsWrite.Transfer w y (s-64) (fileIndex x o) x.ram v z.ram

theorem recordedBody {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x : View}
    (hw : valid w) (C : Prop) (src : Source w i s ret x) (o : Fin 128) :
    Body w C i s ret x o (RecordedAt w s) := by
  intro reg
  obtain ⟨cost,v,_,small,call⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.exactWriteX
      (P := CopyGuard.Entry i) hw C (s-64) (fileIndex x o) x.ram
      (filePos x.ram o) (size x) (sizeBound x)
  exact ⟨cost,v,small,fun y entry => call y (SlotModel.RamfsWrite.fileStart src reg entry)⟩

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
