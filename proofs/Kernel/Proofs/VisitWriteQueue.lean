import Kernel.Proofs.VisitWriteQueueFrames
import Kernel.Proofs.AssemblyQueueRow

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
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j n cost l t : Nat} {i : Fin 16} {ip : Addr}

theorem replyQueue {x : View} (hb : Booted pin w e b)
    (queue : QueueCut e sig b l c)
    (reply : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c t d)
    (tram : x.ram = memStore (view c).ram (raxCell i) (view c).regs[0])
    (mt : Matches x (view d)) : QueueCut e sig b t d := by
  have fr : Frame (FreshKeepW i) c.cpu.external d.cpu.external :=
    (replyKeep tram mt).mono fun _ hp => hp.1
  exact queue.quiet hb reply
    (fun s => ((Altered.Step.ofAvoid s kept_roles).guarded hb.1).toQuietCpu)
    (FreshKeepW.driver fr) (QueueCut.freshIndices fr)

theorem pickQueue {r : Addr} (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (queue : QueueCut e sig b j (traceWith e sig b j))
    (pick : Pick w e sig b j n i ip r cost t d)
    (frame : Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external) :
    QueueCut e sig b t d := by
  obtain ⟨_,_,pre,_,body,_⟩ := pick.post.route
  exact queue.fresh entry (queueTrace entry.here.boot.1 pre body)
    (fun s => s.toQuietCpu) (frame.mono fun _ hp => hp.1)

theorem parkQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l c)
    (p : Blocked.Ready w e sig b i j l c) (tr : Transfer (traceWith e sig b) j l)
    (prior : ParkLocal (traceWith e sig b) l c) (queue : QueueCut e sig b l c) :
    PhysicalPlan VisitInvariant w e sig b
      (fun t d => ParkStop w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
        ParkLocal (traceWith e sig b) t d ∧ QueueCut e sig b t d) l c := by
  have cut := entry.backedVisit.forgetBacking.cut path
  have act := cut.actual
  subst c
  have run : memLoad (traceWith e sig b l).cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have np : procWord i (traceWith e sig b l).cpu.external 14 ≠ 6 := by
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold RetryNumber
    decide
  have nr : memLoad (traceWith e sig b l).cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    exact np
  have ticks := blockPlan (sig := sig) (l := l) cut.boot.2.1 p.selected p.reply p.ret run p.block nr
  refine ⟨16,by decide,?_⟩
  apply (guardedUpdatePlan cut.boot cut.covered p.common.device p.registered cut.balance
    (cut.extra p.seen).calibrated cut.held ticks.history
    (fun _ s => ⟨s.raw.strong b,s.raw.guarded cut.boot.1⟩)
    (fun _ span edge s => s.update cut.boot
      ⟨l,_,p.common.device,p.registered,cut.covered,
        span.map fun _ _ _ _ _ hit => hit.raw.guarded cut.boot.1⟩ edge)).history.weaken
  rintro t d ⟨physical,_,span,_,sel,kept,data,blocked⟩
  have raw := span.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx : d.cpu.MXCSR = (traceWith e sig b l).cpu.MXCSR :=
    raw.fold (fun _ z => z.cpu.MXCSR = (traceWith e sig b l).cpu.MXCSR) rfl
      fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  refine ⟨Blocked.scanBlocked p.waitingScan raw sel kept data mx blocked p.runnable p.saved p.retry,
    parkTransfer p tr raw blocked sel.ready.core.priv,
    ⟨⟨blockWait call path p prior.1.wait physical sel.ready.core.priv blocked,?_⟩,
      prior.2.after (blockEndpoint p raw blocked)⟩,
    queue.quiet cut.boot raw (fun s => (s.guarded cut.boot.1).toQuietCpu)
      (ParkWake.driver (Blocked.blockOutside blocked.stored)) (blockIndices blocked)⟩
  rw [(physical.traced rfl cut.covered).2.1]
  apply prior.1.parent.store blocked.store (by decide)
  intro _
  have store := blocked.store
  exact ⟨fun zero => (by decide : (1 : BitVec 32) ≠ 0) (p.runnable.symm.trans zero),
    fieldEq (store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))) (by decide),
    .inr (fieldEq (store.apart (by decide) (by decide) (by decide)
      (.inr (.inl (by decide)))) (by decide))⟩

theorem finishQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (eligible : RetryNumber (regRax (traceWith e sig b j).cpu))
    (away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36)
    (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external))
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b
      (fun l d => MayPark w e sig b j i l d ∧ Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l d ∧ QueueCut e sig b l d)
      (j+1) (traceWith e sig b (j+1)) := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨m,total⟩ := Cost.bindVariable plan.history
    (S := fun l d => MayPark w e sig b j i l d ∧ Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l d ∧ QueueCut e sig b l d) (by
    rintro l c ⟨path,_,long,rp,filter⟩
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
      obtain ⟨m,_,tail⟩ := parkQueue entry call path ready tr prior current
      exact ⟨m,tail.weaken fun out => ⟨.inr out.1,out.2⟩⟩
    obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered cut.boot chk call.covered entry.src.registered
    have origin : ServiceOrigin w e sig b l (traceWith e sig b l) :=
      ⟨j+1,_,dev,reg,call.covered,guarded⟩
    have cal := (cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩).calibrated
    have tail := origin.leaves cut.boot cut.covered cut.balance cal cut.held
      (answerFilter call.env entry.here entry.src chk call rp long bl)
    refine ⟨14,tail.history.weaken ?_⟩
    rintro t d ⟨span,_,pick,res,frame,kept⟩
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

theorem writeQueue : QueueRow (fun r _ _ _ => r = 1) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq (by simpa using ok)
  obtain ⟨m,pos,path⟩ := repliedLocal entry.backedVisit.forgetBacking call nr
  exact finishQueue entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by rw [nr]; decide) pos path queue

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
