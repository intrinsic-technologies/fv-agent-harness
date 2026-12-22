import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.VisitRefusalQueue
import Kernel.Proofs.SlotArchQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits ordinaryCallPlan debugProtection)
open SlotModel.SysTransition (IssuedCall PidStep AnswerWords OutsideCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (FreshKeepW)
open Assembly.Slice (UserResources Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l m n cost : Nat} {i : Fin 16} {ip r : Addr}

section
theorem framedCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ k a,
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a m r t d))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot)
    plan fun s => .inl s
  obtain ⟨t,d,jt,tl,_,_,path,lo,k,a,out⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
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
  exact scheduledCut call ready out.queued.toScheduledAnswer
    (fun _ ne => FreshKeepW.held fresh ne) (by omega) tl

theorem getpidCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 31)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
    fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
      (SlotModel.SysTransition.GetpidRow.Framed.getpidAnswer ent.origin nr)
  exact framedCut entry call (by omega) plan lt user

theorem refusedCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain ⟨_,_,_,pos,_,plan⟩ := SlotModel.SysTransition.History.VisitRefusal.refusalPlan call nr
  exact framedCut entry call pos plan lt user
end

open RunGuardCold.SysArch

theorem archCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 21)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      (fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (SlotModel.SysArch.Framed.rejectedAnswer ent.origin nr bad))
    exact framedCut entry call (by unfold SlotModel.SysArch.rejectedCost at sz; omega) plan lt user
  have ent := handlerEntry entry
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr (Classical.not_not.mp bad)
  have phys := archPhysPlan ent (debugProtection entry.here.boot) plan.history
  obtain ⟨t,f,jt,tl,_,_,path0,len,ans⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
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
  refine ⟨t,f,by omega,tl,fun v ne _ => (heldKeep outer v ne).mono fun _ hp => hp.held,
    .inr ⟨0,ready,call.start,?_,ProcessRun.role_eq (off := 692) (roleKeep outer) i
      (by decide) (by decide),ready.runnable,ready.peers.mode⟩⟩
  intro q hq
  have word := (words.transfer my.mem) q hq
  rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from dispatch.regs] at word
  exact word

end Kernel.Proofs.Direct.ProcessSwitch
