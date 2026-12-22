import Kernel.Proofs.ProcessFilesWriteLeafMapped
import Kernel.Proofs.ProcessFilesWriteLeafSelect

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Limit)

ramfs_expand finishMap
ramfs_expand mappedWrite
tamex_read SlotModel.RamfsWrite.Expanded.finishMap
tamex_read SlotModel.RamfsWrite.Expanded.mappedWrite

theorem mappedWriteX {w : InitialWorld} (hw : valid w) (C : Prop)
    (s : Addr) (i : Nat) (m : Ram) (off len : Addr) (bound : len.toNat ≤ 4096) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ Limit off v ∧ ∀ x, Start w s i m off len x →
      HighCert.ATrackX w C SysTransition.PhysKeep (fun _ => False) (HighCopy.PoolLog w) n x
        (Mapped w x s i m v) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Expanded.mappedWrite
    hw (physAway w) C s i m off len bound

tames_read SlotModel.RamfsWrite.mappedWriteX
copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.mappedWriteX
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
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.mappedWriteX

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open SlotModel.DwordCompare.Write
open SlotModel.SysTransition (NonRow PhysKeep)

variable {w : InitialWorld} {i : Fin 16} {x z : View} {s ret : Addr} {C : Prop}

theorem Final.counted (ans : Final w x i s ret z) : Counted w x i s ret z := by
  rcases ans.1 with low | ⟨o,v,out,small,_⟩
  · exact .inl low
  exact .inr ⟨o,v,out,small⟩

theorem finalTrack (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x) :
    ∃ n, 0 < n ∧ SlotModel.HighCert.FileTrack (CopyGuard.Entry i) w C (NonRow PhysKeep)
      (fun _ => False) (SlotModel.HighCopy.PoolLog w) n x (Final w x i s ret) := by
  suffices ∃ n, SlotModel.HighCert.FileTrack (CopyGuard.Entry i) w C (NonRow PhysKeep)
      (fun _ => False) (SlotModel.HighCopy.PoolLog w) n x (Final w x i s ret) by
    obtain ⟨n,t⟩ := this
    exact ⟨n,ATrackTP.pos t.toP (fun p => RawPost.not_entry src p.counted.raw),t⟩
  rcases Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseP
    hw Ci src.toInput src.tables with ⟨n,low⟩ | ⟨o,reg,n,run⟩
  · exact ⟨n,low.weaken fun _ q => ⟨.inl q,.unchanged (lowMetadata src.area q)⟩⟩
  obtain ⟨cost,v,_,small,lim,call⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.mappedWriteX
      (P := CopyGuard.Entry i) hw C (s-64) (fileIndex x o) x.ram
      (filePos x.ram o) (size x) (sizeBound x)
  refine ⟨n+(cost+(checkCost v+4)),SlotModel.HighCert.FileTrack.mono (K := PhysKeep)
    (SlotModel.HighCert.FileTrack.bind (k := cost+(checkCost v+4)) run ?_) (fun _ hp => hp.1)⟩
  intro y entry
  refine (call y (SlotModel.RamfsWrite.fileStart src reg entry)).bind ?_
  rintro z ⟨q,change⟩
  have st := src.area.deep src.deep
  obtain ⟨tables,same⟩ := changeTables (entry.tables src) st reg.bound reg.dir q.toChanged q.state
  have fr := exitRetained (k := o) src reg.bound q.toChanged
  refine SlotModel.HighCert.FileTrack.weaken
    (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileEntry.finishP
      entry src.call q.returned fr q.keep) ?_
  intro u a
  refine ⟨.inr ⟨o,v,⟨reg,a.out,a.pos,?_,a.tables tables,
    channelsTrans (channelsTrans (entry.channels src.area) same) a.channels⟩,small,lim⟩,
    change.after (a.frame.mono fun _ hp => outsideOffset.tables o (.inl hp))⟩
  exact (entry.frame.mono fun _ hp => hp.1).trans
    ((q.frame.mono fun _ hp => hp.2).trans (a.frame.mono fun _ hp => hp.1.2))

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
