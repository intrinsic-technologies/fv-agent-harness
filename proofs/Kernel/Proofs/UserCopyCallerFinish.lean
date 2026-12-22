import Kernel.Proofs.UserCopyCallerBlock
import Kernel.Proofs.UserCopyNoEntryReap
import Kernel.Proofs.UserCopyFsReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.Kill (fieldEq)
open SlotModel.SysTransition (IssuedCall stateCell raxCell state_field rax_field procWord)
open Assembly.Slice (MayPark ParkStop RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j n cost l t : Nat} {i : Fin 16} {ip : Addr}

theorem parkQueueChecked (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l c)
    (p : Blocked.Ready w e sig b i j l c) (tr : Transfer (traceWith e sig b) j l)
    (prior : ParkLocal (traceWith e sig b) l c) (queue : QueueCut e sig b l c) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b
      (fun t d => ParkStop w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
        ParkLocal (traceWith e sig b) t d ∧ QueueCut e sig b t d) l c := by
  have cut := entry.backedVisit.forgetBacking.cut path
  obtain ⟨m,pos,tail⟩ :=
    Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.parkQueue
      entry call path p tr prior queue
  have checked := CopyGuard.offTrace tail cut.actual cut.covered (fun s => s.2)
  exact ⟨m,pos,checked.map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩⟩

theorem replySuffix {R : Resume.Post}
    (cut : AtCut VisitInvariant w e sig b j l (traceWith e sig b l))
    (seen : (traceWith e sig b j).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b l (traceWith e sig b l))
    (reg : RunService.Registration e sig b l (traceWith e sig b l))
    (raw : CopyGuard.NoPlan e sig (Leaf HistKept w e sig) 14 l (traceWith e sig b l) R) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b)
      14 l (traceWith e sig b l) (fun t d =>
        Span e sig (PhysicalTick VisitInvariant w e sig b) l (traceWith e sig b l) t d ∧
        l + 14 ≤ t ∧ R t d) := by
  have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
  have physical := CopyGuard.NonCopy.passivePlan (H := VisitInvariant)
    cut.boot cut.covered dev reg cut.balance cal cut.held raw
    (fun s => Leaf.checked cut.boot.1 s)
    (fun _ _ edge s => Leaf.effects cut.boot edge s (Leaf.preserve cut.boot edge s))
  have checked := CopyGuard.offTrace (CopyGuard.NoPlan.history physical) rfl cut.covered (fun s => s.2)
  exact checked.map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩

theorem finishQueueChecked (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (eligible : RetryNumber (regRax (traceWith e sig b j).cpu))
    (away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36)
    (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external))
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b
      (fun l d => MayPark w e sig b j i l d ∧ Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l d ∧ QueueCut e sig b l d)
      (j+1) (traceWith e sig b (j+1)) := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨m,total⟩ := Cost.bindVariable plan.history
    (S := fun l d => MayPark w e sig b j i l d ∧ Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l d ∧ QueueCut e sig b l d) (by
    rintro l c ⟨fullPath,_,long,rp,filter⟩
    have path := fullPath.map (Q := PhysicalTick VisitInvariant w e sig b)
      (fun _ _ _ _ _ s => s.1)
    have cut := entry.backedVisit.forgetBacking.cut path
    have act := cut.actual
    subst c
    obtain ⟨k,a,pre,ent,body,_,keep,_⟩ := rp.route
    have guarded := queueTrace cut.boot.1 pre body
    by_cases bl : (view (traceWith e sig b l)).regs[0] = KernelObjects.Dispatch.kBlock
    · have ready := rp.blocked entry.here entry.src chk call pos long eligible bl
      have frame : Frame (FreshKeep i) (traceWith e sig b j).cpu.external
          (traceWith e sig b l).cpu.external := (ent.frame.mono fun _ hp => hp.1).trans keep
      have tr := transferHeld entry.src away (l := l) rfl rp.ready.core.priv
        ((FreshKeep.guards frame).mono fun _ hp => .inr hp) (fun _ ne => FreshKeep.held frame ne)
      have prior := entry.freshLocal path rp.ready.core.priv ready.runnable
        (frame.mono fun _ hp => hp.1) filter
      have current := queue.fresh entry guarded (fun s => s.toQuietCpu)
        (frame.mono fun _ hp => hp.1)
      obtain ⟨m,_,terminal⟩ := parkQueueChecked entry call path ready tr prior current
      exact ⟨m,terminal.weaken fun out => ⟨.inr out.1,out.2⟩⟩
    obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered cut.boot chk call.covered entry.src.registered
    have origin : ServiceOrigin w e sig b l (traceWith e sig b l) :=
      ⟨j+1,_,dev,reg,call.covered,guarded⟩
    have cal := (cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩).calibrated
    have reply :=
      Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.answerLeafL
        call.env entry.here entry.src chk call rp long bl
    have tail := Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.leaves
      cut.boot cut.covered origin cut.balance cal cut.held reply
    have checked := CopyGuard.offTrace tail rfl cut.covered (fun s => s.2)
    have terminal := checked.map (Q := CopyGuard.PhysicalTick VisitInvariant w e sig b)
      (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)
    refine ⟨14,terminal.history.weaken ?_⟩
    rintro t d ⟨actual,_,⟨pick,res,frame⟩,kept⟩
    have span := actual.map (Q := PhysicalTick VisitInvariant w e sig b) (fun _ _ _ _ _ s => s.1)
    have priv : d.cpu.CPL = 0 := pick.post.answer.selected.ready.core.priv
    have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec pick.post.runnable)
    have full := path.trans span
    exact ⟨.inl ⟨_,pick.ready pos res⟩,
      transferHeld entry.src away (entry.backedVisit.forgetBacking.cut full).actual priv
        ((FreshKeep.guards frame).mono fun _ hp => .inr hp) (fun _ ne => FreshKeep.held frame ne),
      entry.freshLocal full priv run (frame.mono fun _ hp => hp.1) (filter.trans kept),
      pickQueue entry queue pick frame⟩)
  exact ⟨cost+m,by omega,total⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
