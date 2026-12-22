import Kernel.Proofs.ProcessRunExecChecked
import Kernel.Proofs.RunGuardAnswerPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer
  AnswerAt Origin GuardBytes)
open Kernel.Proofs.Direct.KeyHandoff (GuardCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {s : TraceStates} {x : View}

theorem exec_answer_closed (o : Origin s j i ip x) (nr : regRax (s j).cpu = 23)
    (closed : field (s j) i lm.procFsCapOff = 0) :
    SysTransition.History.Safe.Proof 217 x (ExecAnswer i x) := by
  apply AvoidCert.bind (k := 34) (exec_route o nr)
  intro u h
  exact (h.reject o closed).bind (k := 14) fun _ denied => h.schedule o denied

theorem exec_history_closed (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 23)
    (closed : field (traceWith e sig b j) i lm.procFsCapOff = 0) :
    ∃ cost, (cost = 217 ∨ cost = 230) ∧
      Resume.PlanCost e sig (PidStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (ExecVisit w e sig b j n i ip) := by
  obtain ⟨cost,sz,first⟩ := h.entryControl
  refine ⟨cost+217,by omega,?_⟩
  apply (first.history.map (Q := PidStep w e sig) (fun _ _ _ _ _ hit => .inl hit)).bind
  rintro k a ⟨pre,lo,src⟩
  have plan := SysTransition.History.follow (k := k) (sig := sig) h.env src.selected
    (exec_answer_closed src.origin nr closed) (.refl _)
  apply (plan.history.map (Q := PidStep w e sig) (fun _ _ _ _ _ hit => .inr hit)).weaken
  rintro l d ⟨path,hi,sel,_,data,v,out,mt⟩
  have atSched := out.serviced src.origin mt
  have answer : ScheduledAnswer w e (traceWith e sig b) j i 0xfffffffffffffff3 d := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro t ht
    have word := atSched.words t ht
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  obtain ⟨cov,eq,_⟩ := path.traced src.state src.covered
  refine ⟨h,nr,closed,
    by omega,cov,eq,?_,answer,SysTransition.History.Step.conditions path src.conditions
      sel.ready sel.kernel,?_,?_⟩
  · exact (pre.map (Q := PidStep w e sig) (fun _ _ _ _ _ hit => .inl hit)).trans
      (path.map fun _ _ _ _ _ hit => .inr hit)
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (src.frame p hp.2))
  · exact dispatch_reads h.env sel.ready.world (pre.map fun _ _ _ _ _ hit => hit.1.1.1) path

theorem checkedExecClosed (h : IssuedCall w e sig b j i n ip) (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 23)
    (closed : field (traceWith e sig b j) i lm.procFsCapOff = 0) :
    ∃ cost, (cost = 217 ∨ cost = 230) ∧
      Resume.PlanCost e sig (Assembly.Slice.CheckedTick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ExecVisit w e sig b j n i ip l d ∧
          UserRun.Conditions w sig l d ∧ Assembly.Commons w e sig b l d ∧
          RunService.Registration e sig b l d ∧ Assembly.Slice.PeerState i d) := by
  obtain ⟨cost,sz,plan⟩ := exec_history_closed h nr closed
  refine ⟨cost,sz,(plan.history.map (Q := Assembly.Slice.CheckedTick w e sig b)
    (fun _ _ _ _ _ step => ⟨step.tick b,GuardCheck.pid step⟩)).weaken ?_⟩
  rintro l d ⟨path,lo,v⟩
  obtain ⟨sys,registered,_⟩ := v.commons hb src.user chk src.registered
  exact ⟨path,lo,v,v.conditions,sys,registered,v.peers src.peers⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (PidStep IssuedCall)
open SlotModel.ProcessRun (ExecVisit)

def ExecPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (cost : Nat) : Resume.Post :=
  fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
    j+1+cost ≤ l ∧ ExecVisit w e sig b j n i ip l d ∧
    UserRun.Conditions w sig l d ∧ Commons w e sig b l d ∧
    RunService.Registration e sig b l d ∧ PeerState i d

structure ExecPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (cost k : Nat) (x : PlatformState) :
    Prop where
  entry : Here w e sig b (j+1) (traceWith e sig b (j+1))
  caller : LaterUser w e sig b j (traceWith e sig b j) i
  post : ExecPost w e sig b j n i ip cost k x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k n cost : Nat} {i : Fin 16} {ip : Addr}

theorem execDeniedPick
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j)
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 23)
    (closed : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0) :
    ∃ cost, (cost = 217 ∨ cost = 230) ∧
      Resume.PlanCost e sig (CheckedTick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (ExecPick w e sig b j n i ip cost) := by
  obtain ⟨cost,sz,plan⟩ := SlotModel.ProcessRun.checkedExecClosed call p.boot src
    (log.user src.user.cpu.ready.slot.user.cpl).1 nr closed
  exact ⟨cost,sz,plan.weaken fun post => ⟨p,src,post⟩⟩

theorem ExecPick.ready {R : PlatformState → Prop}
    (p : ExecPick w e sig b j n i ip cost k x) (positive : 0 < cost) (res : R x) :
    AnswerReady w e sig b R i 0xfffffffffffffff3 k x := by
  obtain ⟨path,len,v,conditions,common,reg,peers⟩ := p.post
  have ticks := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
    ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩
  refine ⟨⟨j+1,_,cost,p.entry,positive,ticks,len⟩,
    ⟨j,by omega,p.caller.user.cpu.ready.slot.user.cpl⟩,v.result.answer.toAtSchedule,
    ⟨_,v.result.answer.words⟩,v.currentWord,?_,v.result.selected,v.result.data,
    conditions,common,reg,peers,res⟩
  exact (ProcessRun.field_load x i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec v.runnable)

theorem ExecPick.directory (p : ExecPick w e sig b j n i ip cost k x) (u : Fin 16) :
    memLoad x.cpu.external (ProcessRun.fieldAddr u 724) 32 =
      memLoad (traceWith e sig b j).cpu.external (ProcessRun.fieldAddr u 724) 32 := by
  obtain ⟨_,_,v,_⟩ := p.post
  have area := ProcessRun.field_workspace u (off := 724) (n := 4) (by omega)
  apply v.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro q lo hi
  have tf := Direct.Schedule.procTF_nat i
  have iu := u.isLt
  rw [ProcessRun.field_nat u (by omega : 724 ≤ 912)] at lo hi
  refine ⟨?_,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  unfold SlotModel.ProcessRun.outsideExec SlotModel.SysTransition.OutsideCall
    Direct.Schedule.OutsideTF Window
  omega

end Kernel.Proofs.Direct.RunGuardCold
