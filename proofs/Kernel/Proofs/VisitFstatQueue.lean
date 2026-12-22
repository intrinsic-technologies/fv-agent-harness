import Kernel.Proofs.VisitFstatQueueFront
import Kernel.Proofs.AssemblyQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalTick PhysicalPlan PhysicalEntry VisitInvariant
  ServiceVisits QueueRow QueueCut transferHeld Transfer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

def QuietTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Check := fun k x y o => PhysicalTick VisitInvariant w e sig b k x y o ∧
  RunService.GuardedCpu w e sig k x y o

theorem fstatBadQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 7)
    (bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i)
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => AnswerStop w e sig b j i l y ∧
      Transfer (traceWith e sig b) j l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y) (j+1) (traceWith e sig b (j+1)) := by
  have ev := entry.backedVisit.forgetBacking
  have hb := ev.here.boot
  obtain ⟨c,pos,plan⟩ := fstatBadFramed call nr bad
  have kept := (ordinaryCallPlanKeep ev (debugOf hb) plan fun s => .inl s).map
    (Q := QuietTick w e sig b) fun _ _ _ _ _ s => ⟨s.1,ordinaryCpu hb.1 (.inl s.2)⟩
  refine ⟨c,pos,(kept.history.map (Q := PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => s.1).weaken ?_⟩
  rintro l d ⟨span,lo,v⟩
  have phys := span.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  have priv := v.result.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Kernel.Proofs.Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec v.runnable)
  have keepW : Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external
      d.cpu.external := v.frame.mono fun _ hp => keepW_files hp
  refine ⟨⟨_,Assembly.Slice.FamilyFiles.visitReady ev.here ev.src ev.log pos v.history lo v⟩,
    transferHeld ev.src (by rw [nr]; decide) (ev.cut phys).actual priv ?_ fun u ne => v.held u ne,
    entry.freshLocal phys priv run keepW (v.frame.mono fun _ hp => filter_files hp i),
    queue.fresh entry span (fun s => s.2.toQuietCpu) keepW⟩
  exact v.frame.mono fun _ hp => ⟨guard_outside_files (.inr hp) i,
    SysTransition.GuardBytes.input (.inr hp)⟩

theorem fstatGoodQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 7)
    (good : ¬ Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i)
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => AnswerStop w e sig b j i l y ∧
      Transfer (traceWith e sig b) j l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y) (j+1) (traceWith e sig b (j+1)) := by
  have ev := entry.backedVisit.forgetBacking
  have hb := ev.here.boot
  have src := ev.src
  have chk := (ev.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,front0⟩ := entryPlanKeep ev call (fun o => routedFstat o nr)
  have front := front0.map (Q := QuietTick w e sig b) fun _ _ _ _ _ s => ⟨s.1,ordinaryCpu hb.1 s.2⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable front.history
    (S := fun l d => (∃ r, RunGuardCold.Fresh.Pick w e sig b j n i ip r (c0+183) l d ∧
      Assembly.Slice.UserResources w d ∧
      Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external) ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) (by
    rintro l h ⟨span,lo,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have pspan := span.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
    have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
    have fd := fdContext src call pre ent hist fresh hd mt rd kp good
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice ev call pre ent hist
      fresh hd mt
    have upto : Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external h.cpu.external :=
      (ent.frame.mono fun _ hp => filter_inputs hp).trans
        ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp =>
          ⟨filter_inputs hp,(filter_files hp i).1.1⟩)
    obtain ⟨count,_,body⟩ := fstatBodyF (b := b) (l := l) fd
      (SlotModel.kernelHandler call.env) pc kc hm
    have typed : Resume.PlanCost e sig (BodyTickS w e sig i b) (count+14) l h (fun t d =>
        (∃ r, RunGuardCold.Fresh.Pick w e sig b j n i ip r (c0+183) t d ∧
          Assembly.Slice.UserResources w d ∧
          Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external) ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) := by
      refine (body.history.map (Q := BodyTickS w e sig i b)
        fun _ _ _ _ _ hit => liftV hit).bind ?_
      rintro t c ⟨_,blo,out,fil⟩
      have rp := RunGuardCold.Fresh.finishAt src call pre ent hist rd kp dk fresh hd mt out.1
      refine ((RunGuardCold.Fresh.VisitStatPath.answerLeafF (cost := c0+183) call.env ev.here
        src chk call rp (by omega) out.2).map (Q := BodyTickS w e sig i b)
        fun _ _ _ _ _ s => .inl (Direct.NetRun.DenialVisit.RowLeaf.fixed
          (P := VisitStatPath.HistKeptF) s)).weaken ?_
      rintro u d ⟨⟨pick,res,keep⟩,fil2⟩
      exact ⟨⟨_,pick,res,keep⟩,(upto.trans fil).trans fil2⟩
    exact ⟨_,(bodyPhysSKeep (ev.cut pspan) src.user.cpu.ready.slot.user.cpl dev reg req typed
      fun hit => hit).map (Q := QuietTick w e sig b) fun _ _ _ _ _ s => ⟨s.1,bodyCpu hb.1 s.2⟩⟩)
  refine ⟨c0+183+m,by omega,(total.history.map (Q := PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => s.1).weaken ?_⟩
  rintro l d ⟨span,_,⟨_,pick,res,keep⟩,fil⟩
  have phys := span.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  have priv := pick.post.answer.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Kernel.Proofs.Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec pick.post.runnable)
  have keepW : Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external
      d.cpu.external := keep.mono fun _ hp => hp.1
  refine ⟨⟨_,pick.ready (by omega) res⟩,transferHeld src (by rw [nr]; decide)
    (ev.cut phys).actual priv ((FreshKeep.guards keep).mono fun _ hp => .inr hp)
    (fun _ ne => FreshKeep.held keep ne),
    entry.freshLocal phys priv run keepW fil,queue.fresh entry span (fun s => s.2.toQuietCpu) keepW⟩

theorem fstatQueue : QueueRow (fun r _ _ _ => r = 7) AnswerStop := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 7 := BitVec.eq_of_toNat_eq (by simpa using ok)
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · exact fstatBadQueue entry call nr bad queue
  · exact fstatGoodQueue entry call nr bad queue

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
