import Kernel.Proofs.ProcessSwitchImageVmPlan
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchExecPeer
import Kernel.Proofs.NanoTimeSlotFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall PidStep OutsideCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (FreshKeepW)
open Assembly.Slice (UserResources ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l m n cost : Nat} {i : Fin 16} {ip r : Addr}

open RunGuardCold.SysArch

theorem framed (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ k a,
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a m r t d))
    : Plan w e sig b j i := by
  apply (plan.plan.map (Q := Tick) fun _ _ _ _ _ step =>
    Tick.pid entry.here.boot.1 (step.elim (fun g => .inl g.1.1) (fun h => .inr h.1.1.1))).weaken
  rintro t d ⟨path,lo,k,a,out⟩
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  have ready : AnswerReady w e sig b (UserResources w) i r t d :=
    RunGuardCold.refusedReady p src call pos
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
  have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
  have fresh : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    outer.mono fun _ hp => ⟨hp.1.2.1,hp.1.1⟩
  apply Finish.answer ready
  intro v ne
  have held := FreshKeepW.held fresh ne
  exact ⟨held.mono fun _ hp => hp.held,pidPeerReads entry ne path held,FreshKeepW.fx fresh v⟩

private theorem archReads {v : Fin 16} {d : PlatformState}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (ne : v ≠ i)
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) k d)
    (fr : Frame (SlotModel.Schedule.HeldBytes v) (traceWith e sig b j).cpu.external
      d.cpu.external) :
    Frame (UserState.Reads v) (traceWith e sig b j).cpu.external d.cpu.external := by
  have first := entry.log.peerReads ne
  have hw := entry.here.boot.1
  rintro p (slot | page | desc)
  · refine path.fold
      (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
      (first p (.inl slot)) ?_
    intro u a c o prev edge hit
    rcases hit with pid | base
    · rcases pid.dispatch with db | kern
      · exact (SlotModel.ProcessRun.debug_slots db v p slot).trans prev
      have step : SlotModel.ExitStep w e sig v 0 u a c o := .inl kern
      exact (step.slot hw v p slot).trans prev
    exact ((baseStable base.1).2 p (SlotModel.NanoTime.slot_outside hw v p slot).1).trans prev
  · exact fr p (.inl page.1)
  exact path.fold
    (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
    (first p (.inr (.inr desc))) fun _ _ _ _ prev _ hit =>
      (hit.descriptors.fields p desc).trans prev

theorem arch : Rows (· = 21) := by
  intro w e sig b j i n ip entry call num
  have nr : regRax (traceWith e sig b j).cpu = 21 := BitVec.eq_of_toNat_eq num
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      (fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (SlotModel.SysArch.Framed.rejectedAnswer ent.origin nr bad))
    exact framed entry call (by unfold SlotModel.SysArch.rejectedCost at sz; omega) plan
  have ent := handlerEntry entry
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr (Classical.not_not.mp bad)
  apply (plan.history.plan.map (Q := Tick) fun _ _ _ _ _ hit =>
    Tick.files (hit.arch.guarded entry.here.boot.1).priv hit.arch.files).weaken
  rintro t f ⟨path0,len,ans⟩
  have path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) t f :=
    path0.map fun _ _ _ _ _ s => ArchPhys.arch s
  have p := ent.here
  have src := ent.src
  have hb := p.boot
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles,channels⟩ := archRegistry call path ch
  have fixA := (ProcessDescriptors.Fixed.call src.user.system.fixed
    ⟨j,Nat.le_refl _,call.call.entered.1⟩ call).files_span
    ⟨j,Nat.le_succ _,call.call.entered.1⟩ rfl call.covered path fun s => s.files
  obtain ⟨files,bal,ends,_⟩ := archFiles call src.user path
  have svc := archInterval call hb src.user chk src.registered path
  obtain ⟨_,a,_,dispatch,_,_,y,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  have ready : AnswerReady w e sig b (UserResources w) i 0 t f :=
    ⟨⟨j+1,_,cost,p,by omega,path.map fun _ _ _ _ edge s => ArchStep.checked s edge b,len⟩,
      ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
      ⟨my.pc.trans sched.pc,by rw [my.regs]; exact sched.sp,by rw [my.regs]; exact sched.tf,
        (my.mem.load (by direct_bounds)).trans sched.ret⟩,
      ⟨_,words.transfer my.mem⟩,ans.currentWord src.user,ans.runWord src.user,sel,ans.data,
      ans.conditions,
      ⟨roles,⟨owner,channels⟩,files,bal,ends,archTables call src.user path,sel.memory,
        svc.finish (ans.counters call),fixA⟩,
      svc.registration,ans.peers src,ans.resources hb src call path⟩
  have outer := ans.outer
  apply Finish.answer ready
  intro v ne
  have held := heldKeep outer v ne
  exact ⟨held.mono fun _ hp => hp.held,archReads entry ne path held,fxKeep outer v⟩

theorem denied (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 23)
    (closed : ExecClosed i (traceWith e sig b) j) : Plan w e sig b j i := by
  obtain ⟨_,_,plan⟩ := SlotModel.ProcessRun.exec_history_closed call nr closed
  apply (plan.plan.map (Q := Tick) fun _ _ _ _ _ hit => Tick.pid entry.here.boot.1 hit).weaken
  intro l d out
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,registered,_⟩ := out.commons entry.here.boot entry.src.user chk entry.src.registered
  have pick : RunGuardCold.ExecPick w e sig b j n i ip 1 l d :=
    ⟨entry.here,entry.src,out.history,by have := out.length; omega,out,out.conditions,sys,registered,
      out.peers entry.src.peers⟩
  apply Finish.answer (pick.answer (by decide))
  intro v ne
  exact ⟨(out.held v ne).mono fun _ hp => hp.held,
    (entry.log.peerReads ne).trans (out.reads v),out.image v⟩

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
