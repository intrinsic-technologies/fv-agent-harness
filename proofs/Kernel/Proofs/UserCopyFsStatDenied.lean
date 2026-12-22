import Kernel.Proofs.UserCopyNoEntryRule
import Kernel.Proofs.VisitFstatQueue
import Kernel.Proofs.VisitStatQueue
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command

run_cmd liftCoreM (run ⟨`Kernel.Proofs.FsStatDenied, rowRules⟩ #[
  `Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.fstatBadFramed,
  `Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeStat,
  `Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat,
  `Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.deniedPlanV])
end Kernel.Proofs.CopyReplay

namespace Kernel.Proofs.Direct.CopyGuard.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Transfer VisitInvariant QueueCut ServiceVisits transferHeld)
open RunGuardCold.Fresh (FreshKeep)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles.FstatVisit (ordinaryCallPlanKeep debugOf ordinaryCpu)
open Assembly.Slice (AnswerStop)
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

open SlotModel.FsRun.FamilyFiles.FstatVisit in
theorem badDescriptor (entry : NetRun.DenialVisit.PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 7)
    (bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i)
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => AnswerStop w e sig b j i l y ∧
      Transfer (traceWith e sig b) j l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y) (j+1) (traceWith e sig b (j+1)) := by
  have ev := entry.backedVisit.forgetBacking
  have hb := ev.here.boot
  obtain ⟨c,pos,plan⟩ :=
    Kernel.Proofs.FsStatDenied.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.fstatBadFramed
      call nr bad
  have guarded := offTrace plan rfl call.covered (fun hit => hit.2)
  have kept := ordinaryCallPlanKeep ev (debugOf hb) guarded (fun hit => .inl hit.1.1)
  refine ⟨c,pos,(kept.history.map (Q := PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => ⟨s.1,s.2.2⟩).weaken ?_⟩
  rintro l d ⟨span,lo,v⟩
  have phys := span.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => s.1
  have priv := v.result.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec v.runnable)
  have keepW : Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external
      d.cpu.external := v.frame.mono fun _ hp => keepW_files hp
  refine ⟨⟨_,Assembly.Slice.FamilyFiles.visitReady ev.here ev.src ev.log pos v.history lo v⟩,
    transferHeld ev.src (by rw [nr]; decide) (ev.cut phys).actual priv ?_ fun u ne => v.held u ne,
    entry.freshLocal phys priv run keepW (v.frame.mono fun _ hp => filter_files hp i),
    queue.fresh entry span (fun s => (ordinaryCpu hb.1 (.inl s.2.1.1)).toQuietCpu) keepW⟩
  exact v.frame.mono fun _ hp => ⟨SlotModel.FsRun.FamilyFiles.guard_outside_files (.inr hp) i,
    SlotModel.SysTransition.GuardBytes.input (.inr hp)⟩

open SlotModel.FsRun.FamilyFiles.VisitStatPath in
theorem noCapability (pe : NetRun.DenialVisit.PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rax : regRax (traceWith e sig b j).cpu = 8 ∨ regRax (traceWith e sig b j).cpu = 9)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0)
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => AnswerStop w e sig b j i l y ∧
      Transfer (traceWith e sig b) j l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y) (j+1) (traceWith e sig b (j+1)) := by
  have entry := pe.backedVisit.forgetBacking
  have hb := entry.here.boot
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36 := by
    rcases rax with a | a <;> rw [a] <;> decide
  let r := regRax (traceWith e sig b j).cpu
  have routeInfo : ∃ len, r.toNat < 36 ∧
      Kernel.Proofs.FsStatDenied.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Route
        0x2082af 0x20843e r len := by
    unfold r
    rcases rax with small | big
    · rw [small]
      exact ⟨12,by decide,
        Kernel.Proofs.FsStatDenied.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeStat⟩
    · rw [big]
      exact ⟨10,by decide,
        Kernel.Proofs.FsStatDenied.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat⟩
  obtain ⟨len,low,route⟩ := routeInfo
  obtain ⟨c,pos,plan⟩ :=
    Kernel.Proofs.FsStatDenied.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.deniedPlanV
      call rfl low route cap
  have guarded := offTrace plan rfl call.covered (fun hit => hit.2)
  have phys := ordinaryCallPlanKeep entry (debugOf hb) guarded (fun hit => hit.1.1)
  refine ⟨c,pos,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2⟩⟩
  rintro l d ⟨typed,_,path,lo,k,a,ent,sched⟩
  have span := typed.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ hit => hit.1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb src.user chk src.registered path
  have keepJ : Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external :=
    (sched.frame.fromInputs ent.frame).mono fun _ hp => ⟨hp.2.1,hp.1⟩
  refine ⟨⟨_,RunGuardCold.refusedReady p src call pos ⟨path,lo,sched.queued,sched.conditions,
    ⟨roles,ch,files,bal,ends,tables,sched.queued.selected.memory,
      svc.finish (sched.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
    svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers sched.queued⟩⟩,?_⟩
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec sched.queued.runnable)
  have priv := sched.queued.selected.ready.core.priv
  have act := (entry.cut span).actual
  subst act
  exact ⟨transferHeld src away rfl priv
    ((FreshKeep.guards keepJ).mono fun _ hp => .inr hp) fun _ ne => FreshKeep.held keepJ ne,
    pe.freshLocal span priv run (keepJ.mono fun _ hp => hp.1)
      (sched.queued.frame.mono fun _ hp => filterOutside i hp),
    queue.fresh pe typed (fun hit => (ordinaryCpu hb.1 hit.2.1.1).toQuietCpu)
      (keepJ.mono fun _ hp => hp.1)⟩

end Kernel.Proofs.Direct.CopyGuard.Stat
