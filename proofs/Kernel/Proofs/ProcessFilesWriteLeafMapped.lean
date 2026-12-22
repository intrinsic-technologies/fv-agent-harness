import Kernel.Proofs.ProcessFilesWriteLeafMapBody
import Kernel.Proofs.ProcessFilesWriteLeafPlan
import Kernel.Proofs.NicAdminMacWriteTrap

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.DwordCompare.Write
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m r t : Ram} {w : InitialWorld} {i : Fin 16} {s ret : Addr}
  {C : Prop} {x z : View}

theorem Change.after (step : Change m r) (fr : Frame FsRun.Metadata r t) : Change m t := by
  cases step with
  | unchanged before => exact .unchanged (before.trans fr)
  | ran hi room fit path endFr => exact .ran hi room fit path (endFr.trans fr)

theorem lowMetadata (area : CopyArea s) (r : LowReturn x i s ret z) :
    Frame FsRun.Metadata x.ram z.ram := by
  cases r with
  | stop _ _ q =>
    apply q.frame.mono
    intro p hp
    have top := area.top
    have below := (area.meta x (FsRun.TableBytes.records (.inl hp)).2).1
    have lower := area.lower
    unfold spill Window at below
    unfold Window
    omega
  | fail _ q =>
    exact q.frame.mono fun _ hp => (area.meta x (FsRun.TableBytes.records (.inl hp)).2).1
  | pipe p _ _ _ _ _ q =>
    refine q.frame.mono fun a hp =>
      ⟨area.meta x (FsRun.TableBytes.records (.inl hp)).2,?_⟩
    unfold Pipe.outsideWrite Window
    rw [Pipe.data_nat,Pipe.count_nat]
    unfold FsRun.Metadata Window at hp
    omega

theorem movedTrack (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x) :
    ∃ n, 0 < n ∧ ReducedWrite w C n x (fun z => RawPost w x i s ret z ∧ Change x.ram z.ram) := by
  suffices ∃ n, ReducedWrite w C n x (fun z => RawPost w x i s ret z ∧ Change x.ram z.ram) by
    obtain ⟨n,t⟩ := this
    exact ⟨n,ATrackTP.pos t (fun p => RawPost.not_entry src p.1),t⟩
  rcases chooseP hw Ci src.toInput src.tables with ⟨n,low⟩ | ⟨o,reg,n,run⟩
  · exact ⟨n,low.weaken fun _ q => ⟨.inl q,.unchanged (lowMetadata src.area q)⟩⟩
  obtain ⟨cost,v,_,_,_,call⟩ := SlotModel.RamfsWrite.mappedWrite hw
    (SlotModel.RamfsWrite.physAway w) C (s-64) (fileIndex x o) x.ram
    (filePos x.ram o) (size x) (sizeBound x)
  refine ⟨n+(cost+(checkCost v+4)),SlotModel.HighCert.ATrackTP.mono
    (K := SlotModel.SysTransition.ParkKeep)
    (SlotModel.HighCert.ATrackTP.bind (k := cost+(checkCost v+4)) run ?_) (fun _ hp => hp.1)⟩
  intro y entry
  have invoke := call y (SlotModel.RamfsWrite.fileStart src reg entry)
  refine (invoke.mono (K' := SlotModel.SysTransition.ParkKeep) (fun _ hp => .inl hp)).bind ?_
  rintro z ⟨q,change⟩
  have st := src.area.deep src.deep
  obtain ⟨tables,same⟩ := changeTables (entry.tables src) st reg.bound reg.dir q.toChanged q.state
  have fr := exitRetained (k := o) src reg.bound q.toChanged
  refine (entry.finishP src.call q.returned fr q.keep).weaken ?_
  intro u a
  refine ⟨.inr ⟨o,v,reg,a.out,a.pos,?_,a.tables tables,
    channelsTrans (channelsTrans (entry.channels src.area) same) a.channels⟩,
    change.after (a.frame.mono fun _ hp => outsideOffset.tables o (.inl hp))⟩
  exact (entry.frame.mono fun _ hp => hp.1).trans
    ((q.frame.mono fun _ hp => hp.2).trans (a.frame.mono fun _ hp => hp.1.2))

variable [Kernel.Proofs.NetworkConfig]

theorem movePlan : MovePlan := by
  intro w e sig a i s ret k C he hw Ci src ready seg kc
  obtain ⟨n,pos,track⟩ := movedTrack hw Ci src
  refine ⟨n,pos,(SlotModel.SysTransition.followCodeK (i := k)
    (SlotModel.SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) track) (SlotModel.Trap.handler he)
    ready seg (.refl _) (.refl _) (SlotModel.HighCopy.PoolLog.protects hw)
    Direct.HighCert.Policy.none trivial
    (fun p => SlotModel.SysTransition.TameKcR.pause p fun _ hp => hp.1.nmi) kc).weaken ?_⟩
  rintro _ c ⟨⟨_,rd,sg,kept,dk,cache,back,z,⟨post,step⟩,rel,stable⟩,code⟩
  exact ⟨⟨⟨rd,sg,kept,dk,cache,back,z,post,rel,stable⟩,code⟩,
    a.cpu.external,.refl _,step.after (rel.direct.mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))⟩

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
