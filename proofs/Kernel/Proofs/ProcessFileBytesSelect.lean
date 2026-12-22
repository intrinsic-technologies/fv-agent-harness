import Kernel.Proofs.ProcessFileBytesMark

namespace Kernel.Proofs.Direct.ProcessFileBytes.Staging
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel.DwordCompare.Write
open ProcessFiles.WriteLeaf (Result Splice spliceOfRecorded)
open SlotModel.RamfsWrite (Recorded CountOrFull)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {d : Fin 32} {o : Fin 128}
    {s ret v : Addr} {x y z : View}

theorem select (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x)
    (fd : x.regs[6] = bump d.val) (slot : slotNumber x.ram i d = o.val+1)
    (kind : ofKind x.ram o.val = 1 ∨ ofKind x.ram o.val = 2) :
    (∃ n v, Track w C i n x fun u => Result w x i s ret o Splice u ∧ u.regs[0] = v) ∨
    (Regular x i o ∧ ∃ n, Track w C i n x (FileEntry x i s ret o)) := by
  by_cases file : ofKind x.ram o.val = 1
  · by_cases deny : accessBits x.ram o = 0
    · exact .inl ⟨31,ebadf,(SlotModel.HighCert.FileTrack.ofStack
        (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.readOnly
          src.call fd slot file deny) stack).weaken fun _ q => ⟨.denied q,q.ax⟩⟩
    obtain ⟨bound,key,dir⟩ := activeFile src.tables.files src.tables.balanced slot file
    rcases Kernel.Proofs.ProcessFileBytesReplay.Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.stageP
      hw Ci src.toInput
      (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.prepareFile
        src.call fd slot file deny) with ⟨bad,n,run⟩ | ⟨ok,n,run⟩
    · exact .inl ⟨n,fault,run.weaken fun _ q => ⟨.fault bad q,q.out.ax⟩⟩
    refine .inr ⟨⟨⟨d,fd,slot⟩,file,deny,bound,key,dir,ok⟩,n+(seekCost x.ram o+5),run.bind ?_⟩
    intro _ staged
    exact Kernel.Proofs.ProcessFileBytesReplay.Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.callFileP
      staged src.toInput bound
  have pipe : ofKind x.ram o.val ≠ 4 := by rw [kind.resolve_left file]; decide
  exact .inl ⟨31,ebadf,(SlotModel.HighCert.FileTrack.ofStack
    (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.wrongKind
      src.call fd slot file pipe) stack).weaken fun _ q => ⟨.denied q,q.ax⟩⟩

theorem finish (src : Source w i s ret x) (reg : Regular x i o) (small : CountOrFull v)
    (entry : FileEntry x i s ret o y)
    (written : Recorded w y (s-64) (fileIndex x o) x.ram v z) :
    Track w C i (checkCost v+4) z fun u => Result w x i s ret o Splice u ∧ u.regs[0] = v := by
  obtain ⟨q,log⟩ := written
  have st := src.area.deep src.deep
  obtain ⟨tables,same⟩ := changeTables (entry.tables src) st reg.bound reg.dir q.toChanged q.state
  have fr := exitRetained (k := o) src reg.bound q.toChanged
  refine SlotModel.HighCert.FileTrack.weaken
    (Kernel.Proofs.ProcessFileBytesReplay.Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileEntry.finishP
      entry src.call q.returned fr q.keep) ?_
  intro u a
  refine ⟨.file ⟨reg,a.out,a.pos,?_,a.tables tables,
    channelsTrans (channelsTrans (entry.channels src.area) same) a.channels⟩ small entry q
    (spliceOfRecorded src entry log) a,a.out.ax⟩
  exact (entry.frame.mono fun _ hp => hp.1).trans
    ((q.frame.mono fun _ hp => hp.2).trans (a.frame.mono fun _ hp => hp.1.2))

end Kernel.Proofs.Direct.ProcessFileBytes.Staging
