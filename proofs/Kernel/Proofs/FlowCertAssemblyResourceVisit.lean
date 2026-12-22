import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.RoleLoaderResourceQueued
import Kernel.Proofs.ScheduleRunResource
import Kernel.Proofs.ScheduleRunRoundDrive
import Kernel.Proofs.ScheduleRunPeerChange
import Kernel.Proofs.ScheduleRunPidFresh

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Schedule (Logged ChangeDetail)
open SlotModel (KernelChecked)
open SlotModel.Schedule (ScanFrame PeerChanged FreshVisit FreshStep ChangeBytes
  Restored Popped flagsRam resourceScan resourceFast resourceFresh resourceChange)
open SlotModel.SysTransition (IssuedCall PidStep Queued PidVisit PidFresh ExitRecord FastResult OutsideCall)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {j k l n : Nat} {i u v : Fin 16}
  {ip sp r f ret addr p : Addr}

theorem ResourceBytes.call (hp : ResourceBytes p) (i : Fin 16) : OutsideCall i p := by
  unfold OutsideCall Schedule.OutsideTF Direct.Window
  rw [Schedule.procTF_nat]
  unfold ResourceBytes UserAlloc.brkArea Direct.Window at hp
  rcases hp with hp | ⟨v,hp⟩
  · omega
  · by_cases eq : v.val = i.val <;> omega

theorem ResourceBytes.restore (hp : ResourceBytes p) (i : Fin 16) :
    SlotModel.Schedule.OutsideRestore i p := by
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Direct.Window Schedule.stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  unfold ResourceBytes UserAlloc.brkArea Direct.Window at hp
  rcases hp with hp | ⟨v,hp⟩
  · omega
  · by_cases eq : v.val = i.val <;> omega

theorem ResourceBytes.change (hp : ResourceBytes p) (i : Fin 16) : ChangeBytes i p := by
  refine ⟨hp.records.input,?_⟩
  unfold FxState.Save.region Direct.Window
  rw [FxState.slot_nat]
  unfold ResourceBytes UserAlloc.brkArea Direct.Window at hp
  rcases hp with hp | ⟨v,hp⟩
  · omega
  · by_cases eq : v.val = i.val <;> omega

theorem ResourceBytes.popped {a c d : View} (rest : Restored i ret a c)
    (pop : Popped (flagsRam c.ram) d) : Frame ResourceBytes a.ram d.ram := by
  rw [pop.ram,flagsRam]
  refine Frame.afterWrite _ _ _ (rest.frame.mono fun _ hp => hp.restore i) (by decide) ?_
  intro q h lo _
  have := h.records.2
  change 0x123ffe8 ≤ q.toNat at lo
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem UserResources.queued (h : UserResources w (traceWith e sig b j))
    (hb : Booted pin w e b) (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l y)
    (out : Queued w e (traceWith e sig b) j i r y) : UserResources w y :=
  h.keep (h.tables.queued out).1 (BootLayout.resourceQueued hb.1 hb.2.1 h.io h.dma call path out)
    (out.frame.mono fun _ hp => ⟨hp.records.input,hp.call i⟩)

theorem UserResources.pid (h : UserResources w (traceWith e sig b j))
    (hb : Booted pin w e b) (out : PidVisit w e sig b j n i ip l y) : UserResources w y :=
  h.keep (h.tables.queued out.queued).1 (BootLayout.resourcePid hb.1 hb.2.1 h.io h.dma out)
    (out.queued.frame.mono fun _ hp => ⟨hp.records.input,hp.call i⟩)

theorem UserResources.scan (h : UserResources w x) (hb : Booted pin w e b)
    (path : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y)
    (out : ScanFrame w e sig l x y) : UserResources w y := by
  have fr : Frame FsRun.Records x.cpu.external y.cpu.external := by
    apply out.frame.mono
    intro p hp
    have := hp.2
    exact ⟨hp.input,by unfold Direct.Window; omega⟩
  exact h.keep (h.tables.frame fr) (resourceScan hb.1 hb.2.1 h.io h.dma path)
    (fr.mono fun _ hp => hp.records)

theorem UserResources.fast (h : UserResources w x) (hb : Booted pin w e b)
    (path : Span e sig (ExitRecord w e sig i f) k x l y)
    (out : FastResult w x i ret (view x) y) : UserResources w y := by
  obtain ⟨_,copy,fr⟩ := out.copied hb.1
  exact h.keep (h.tables.resumed hb.1 out).1 (resourceFast hb.1 hb.2.1 h.io h.dma path)
    ((copy.frame.mono fun _ hp => hp.restore i).trans (fr.mono fun _ hp => hp.records.input))

theorem UserResources.switched (h : UserResources w x) (hb : Booted pin w e b)
    (path : Span e sig (Logged e sig (ChangeDetail w e sig u)) k x l y)
    (fr : Frame (ChangeBytes u) x.cpu.external y.cpu.external)
    (pr : Present y.cpu.external) : UserResources w y :=
  h.keep (h.tables.of_present (SlotModel.FsRecovery.Slice.switch_fields (i := u) fr) pr)
    (resourceChange hb.1 hb.2.1 h.io h.dma path) (fr.mono fun _ hp => hp.change u)

theorem UserResources.change (h : UserResources w x) (hb : Booted pin w e b)
    (path : Span e sig (Logged e sig (ChangeDetail w e sig u)) k x l y)
    (out : PeerChanged w e sig u v ret addr l x y) : UserResources w y :=
  h.switched hb path out.frame out.selected.ready.present

theorem UserResources.fresh (h : UserResources w x) (hb : Booted pin w e b)
    (path : Span e sig (Logged e sig (FreshStep w e sig)) k x l y)
    (out : FreshVisit w e sig v ip sp k x l y) : UserResources w y := by
  obtain ⟨_,_,_,_,_,_,rest,pop,_,_,back,_⟩ := out
  have fr := (FsRun.TableBytes.popped rest pop).trans
    (back.entered.frame.mono fun _ hp => hp.records.input)
  exact h.keep (h.tables.of_present fr back.support.present) (resourceFresh hb.1 hb.2.1 h.io h.dma path)
    ((ResourceBytes.popped rest pop).trans (back.entered.frame.mono fun _ hp => hp.records.input))

theorem UserResources.successor (h : UserResources w x) (hb : Booted pin w e b)
    (out : PidFresh w e sig b j i ip sp k x l y) : UserResources w y := by
  obtain ⟨_,_,_,_,path,ch,tail,land⟩ := out.split
  exact (h.switched hb path ch.frame ch.selected.ready.present).fresh hb tail land

end Kernel.Proofs.Direct.Assembly.Slice
