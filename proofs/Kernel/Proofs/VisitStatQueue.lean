import Kernel.Proofs.VisitStatPathLocal
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.SysTransitionParkGuarded
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatQueue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (OrdinaryCall VisitInvariant GuardedUpdate
  DebugProtection guardedUpdatePlanKeep prefixVisitEffects transferHeld QueueRow)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept FreshKeep)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.ProcessRun (field lm)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem statQueue :
    QueueRow (fun r _ _ _ => r = 8 ∨ r = 9) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip pe call ok queue
  have entry := pe.backedVisit.forgetBacking
  have db : DebugProtection w e sig b := fun actual dbg ent pre =>
    Direct.NetRun.debugDeliveryProtected pe.here.boot actual dbg ent pre
  have special : SpecialLift := outLift
  have rax : regRax (traceWith e sig b j).cpu = 8 ∨ regRax (traceWith e sig b j).cpu = 9 := by
    rcases ok with a | a
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [a]; rfl))
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [a]; rfl))
  have away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36 := by
    rcases rax with a | a <;> rw [a] <;> decide
  let r := regRax (traceWith e sig b j).cpu
  have routeInfo : ∃ len, r.toNat < 36 ∧ r ≠ 19 ∧
      SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r len ∧
      SysTransition.handler r.toNat = 0x204250 := by
    unfold r
    rcases rax with small | big
    · rw [small]
      exact ⟨12,by decide,by decide,Framed.Safe.routeStat,rfl⟩
    · rw [big]
      exact ⟨10,by decide,by decide,Framed.Safe.routeLstat,rfl⟩
  obtain ⟨len,low,ordinary,route,land⟩ := routeInfo
  have hb := entry.here.boot
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk p.covered src.registered
  have checkO : ∀ {t a c o}, OrdinaryCall w e sig t a c o →
      Assembly.Slice.StrongTick w e sig b t a c o ∧ RunService.GuardedCpu w e sig t a c o := by
    intro t a c o hit
    rcases hit with pre | leaf
    · have q := SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 pre
      exact ⟨q.2.1,q.1⟩
    · exact Direct.NetRun.DenialVisit.RowLeaf.checked hb.1 leaf
  have checkS : ∀ {t a c o}, StatVisit w e sig i b t a c o →
      Assembly.Slice.StrongTick w e sig b t a c o ∧ RunService.GuardedCpu w e sig t a c o := by
    intro t a c o hit
    rcases hit with ord | vt
    · exact checkO ord
    · exact ⟨(VTick.tick vt).strong,vt.2.1.2.2.2.2.1⟩
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨c,pos,plan⟩ := deniedPlanV call rfl low route cap
    have phys := guardedUpdatePlanKeep hb p.covered dev reg entry.balance entry.calibrated
      entry.current.1 plan (fun _ hit => checkO hit)
      (fun _ _ edge hit => by
        rcases hit with pre | leaf
        · exact (prefixVisitEffects hb db edge pre).update
        · exact (Direct.NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf).update)
    refine ⟨c,pos,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => hit.1⟩
    rintro l d ⟨typed,_,path,lo,k,a,ent,sched⟩
    have span := typed.map (Q := Direct.NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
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
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec sched.queued.runnable)
    have priv := sched.queued.selected.ready.core.priv
    have act := (entry.cut span).actual
    subst act
    exact ⟨transferHeld src away rfl priv
      ((FreshKeep.guards keepJ).mono fun _ hp => .inr hp) fun _ ne => FreshKeep.held keepJ ne,
      pe.freshLocal span priv run (keepJ.mono fun _ hp => hp.1)
        (sched.queued.frame.mono fun _ hp => filterOutside i hp),
      queue.fresh pe typed (fun hit => (checkO hit.2).2.toQuietCpu) (keepJ.mono fun _ hp => hp.1)⟩
  obtain ⟨cost,pos,plan⟩ := vStatRepliedL p src call rfl low ordinary route land cap
  have full : Resume.PlanCost e sig (StatVisit w e sig i b) (cost+14) (j+1)
      (traceWith e sig b (j+1)) (fun l d => Assembly.Slice.AnswerStop w e sig b j i l d ∧
        Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        d.cpu.CPL = 0 ∧ SlotModel.Schedule.stateWord d.cpu.external i = 1 ∧
        Frame FilterBytes (traceWith e sig b j).cpu.external d.cpu.external) := by
    refine plan.history.bind ?_
    rintro l c ⟨_,long,⟨rp,nb⟩,toC⟩
    apply ((RunGuardCold.Fresh.VisitStatPath.answerLeafL call.env p src chk call rp long nb).map
      (Q := StatVisit w e sig i b) fun _ _ _ _ _ s => .inl (.inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed (P := HistKept) s))).weaken
    rintro _ d ⟨⟨pick,res,keepJ⟩,toD⟩
    exact ⟨⟨_,pick.ready pos res⟩,keepJ,pick.post.answer.selected.ready.core.priv,
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec pick.post.runnable),toC.trans toD⟩
  have phys := guardedUpdatePlanKeep hb p.covered dev reg entry.balance entry.calibrated
    entry.current.1 full (fun _ hit => checkS hit)
    (fun _ _ edge hit => by
      rcases hit with (pre | leaf) | vt
      · exact (prefixVisitEffects hb db edge pre).update
      · exact (Direct.NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf).update
      · rcases vt.1 with leaf | resolve | out
        · exact (Direct.NetRun.DenialVisit.Leaf.visitEffects hb edge leaf).update
        · exact (Resolve.CallTickS.effects hb edge resolve vt.2.1).update
        · exact special hb edge out vt.2)
  refine ⟨cost+14,by omega,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => hit.1⟩
  rintro l d ⟨typed,_,stop,keepJ,priv,run,filter⟩
  have span := typed.map (Q := Direct.NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ hit => hit.1
  have act := (entry.cut span).actual
  subst act
  exact ⟨stop,transferHeld src away rfl priv
    ((FreshKeep.guards keepJ).mono fun _ hp => .inr hp) fun _ ne => FreshKeep.held keepJ ne,
    pe.freshLocal span priv run (keepJ.mono fun _ hp => hp.1) filter,
    queue.fresh pe typed (fun hit => (checkS hit.2).2.toQuietCpu) (keepJ.mono fun _ hp => hp.1)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatQueue
