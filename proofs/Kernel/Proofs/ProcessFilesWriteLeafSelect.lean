import Kernel.Proofs.ProcessFilesWriteCountSites

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel.SysTransition (PhysKeep phys_kstack)
open SlotModel.DwordCompare.Write
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {d : Fin 32} {o : Fin 128}
  {s ret : Addr} {x z : View}

abbrev Report := View → Fin 128 → Addr → View → View → Prop

abbrev Track (w : InitialWorld) (C : Prop) (i : Fin 16) :=
  SlotModel.HighCert.FileTrack (CopyGuard.Entry i) w C PhysKeep (fun _ => False) (SlotModel.HighCopy.PoolLog w)

def Body (w : InitialWorld) (C : Prop) (i : Fin 16) (s ret : Addr)
    (x : View) (o : Fin 128) (Q : Report) : Prop :=
  Regular x i o → ∃ m v, SlotModel.RamfsWrite.CountOrFull v ∧
    ∀ y, FileEntry x i s ret o y → Track w C i m y fun z =>
      SlotModel.ColdGuardWrite.Exit w y (s-64) (fileIndex x o) v z ∧ Q x o v y z

inductive Result (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr)
    (o : Fin 128) (Q : Report) (u : View) : Prop
  | denied : Quick x (s+80) ret ebadf u → Result w x i s ret o Q u
  | fault : result x i ≠ 0 → Faulted x s ret u → Result w x i s ret o Q u
  | file {v : Addr} {y z : View} : Written w x i s ret o v u → SlotModel.RamfsWrite.CountOrFull v →
      FileEntry x i s ret o y → SlotModel.ColdGuardWrite.Exit w y (s-64) (fileIndex x o) v z →
      Q x o v y z → FileDone x s ret o v z.ram u → Result w x i s ret o Q u

variable {Q : Report}

theorem Result.raw (r : Result w x i s ret o Q z) : RawPost w x i s ret z := by
  cases r with
  | denied q => exact .inl (.stop _ (.inl rfl) q)
  | fault bad q => exact .inl (.fail bad q)
  | file out _ _ _ _ _ => exact .inr ⟨_,_,out⟩

theorem Result.nonblock (r : Result w x i s ret o Q z) :
    z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  cases r with
  | denied q => rw [q.ax]; decide
  | fault _ q => rw [q.out.ax]; decide
  | file out small _ _ _ _ =>
    rw [out.out.ax]
    intro blocked
    rw [blocked] at small
    exact (by unfold SlotModel.RamfsWrite.CountOrFull; decide : ¬ SlotModel.RamfsWrite.CountOrFull KernelObjects.Dispatch.kBlock) small

theorem countedBody (hw : valid w) (C : Prop) (src : Source w i s ret x) (o : Fin 128) :
    Body w C i s ret x o (fun _ _ _ _ _ => True) := by
  intro reg
  obtain ⟨m,v,_,small,call⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.fileCountX
      (P := CopyGuard.Entry i) hw C src o reg
  exact ⟨m,v,small,fun y entry => (call y entry).weaken fun _ q => ⟨q,trivial⟩⟩

theorem selected (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x)
    (fd : x.regs[6] = bump d.val) (slot : slotNumber x.ram i d = o.val+1)
    (kind : ofKind x.ram o.val = 1 ∨ ofKind x.ram o.val = 2)
    (body : Body w C i s ret x o Q) :
    ∃ n, 0 < n ∧ Track w C i n x (Result w x i s ret o Q) := by
  suffices ∃ n, Track w C i n x (Result w x i s ret o Q) by
    obtain ⟨n,t⟩ := this
    exact ⟨n,ATrackTP.pos t.toP (fun r => RawPost.not_entry src r.raw),t⟩
  by_cases file : ofKind x.ram o.val = 1
  · by_cases deny : accessBits x.ram o = 0
    · exact ⟨31,(SlotModel.HighCert.FileTrack.ofStack
        (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.readOnly
          src.call fd slot file deny) phys_kstack).weaken fun _ q => .denied q⟩
    obtain ⟨bound,key,dir⟩ := activeFile src.tables.files src.tables.balanced slot file
    rcases Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.stageP
      hw Ci src.toInput
      (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.prepareFile
        src.call fd slot file deny) with ⟨bad,n,run⟩ | ⟨ok,n,run⟩
    · exact ⟨n,run.weaken fun _ q => .fault bad q⟩
    have reg : Regular x i o := ⟨⟨d,fd,slot⟩,file,deny,bound,key,dir,ok⟩
    obtain ⟨m,v,small,call⟩ := body reg
    refine ⟨n+((seekCost x.ram o + 5)+(m+(checkCost v+4))),run.bind ?_⟩
    intro _ staged
    refine SlotModel.HighCert.FileTrack.bind
      (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.callFileP
        staged src.toInput bound) ?_
    intro y entry
    refine (call y entry).bind ?_
    rintro z ⟨q,report⟩
    have st := src.area.deep src.deep
    obtain ⟨tables,same⟩ := changeTables (entry.tables src) st reg.bound reg.dir q.toChanged q.state
    have fr := exitRetained (k := o) src reg.bound q.toChanged
    refine SlotModel.HighCert.FileTrack.weaken
      (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileEntry.finishP
        entry src.call q.returned fr q.keep) ?_
    intro u a
    refine .file ⟨reg,a.out,a.pos,?_,a.tables tables,
      channelsTrans (channelsTrans (entry.channels src.area) same) a.channels⟩ small entry q report a
    exact (entry.frame.mono fun _ hp => hp.1).trans
      ((q.frame.mono fun _ hp => hp.2).trans (a.frame.mono fun _ hp => hp.1.2))
  have pipe : ofKind x.ram o.val ≠ 4 := by rw [kind.resolve_left file]; decide
  exact ⟨31,(SlotModel.HighCert.FileTrack.ofStack
    (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.wrongKind
      src.call fd slot file pipe) phys_kstack).weaken fun _ q => .denied q⟩

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
