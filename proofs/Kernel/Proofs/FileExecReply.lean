import Kernel.Proofs.FileExecRefusal
import Kernel.Proofs.FileExecReplyDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (AnswerModel PreKept ReplyKeep returnKept savedKept
  outsideFromStack guard_outside_pre outsidePre)
open SlotModel.ProcessRun.Family (mixedAnswerReady)
open SlotModel.SysTransition.Driver
open SlotModel.SysTransition (IssuedCall)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry AtSchedule ScheduledAnswer
  GuardBytes stateCell state_field rax_nat answer_write Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l t n : Nat} {claim : Prop} {ip v : Addr} {u z : View}

theorem replyProof (safe : ProcessFilePool.SafeReply) (ent : AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) (h : Returned u.regs v z)
    (kept : Frame PreKept (execStack u.regs u.ram) z.ram) (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    Framed.ExecReply.Cert 14 z (AnswerModel (traceWith e sig b) j i v) := by
  obtain ⟨y,f,keep,mem⟩ := route.fresh
  have reply : Reply i z := ⟨h.pc,h.sp,
    h.bx.trans ((keep 3 (by decide) (by decide)).trans f.bx),
    h.stride.trans ((keep 15 (by decide) (by decide)).trans f.stride)⟩
  have fr : Frame ReplyKeep (SlotModel.SysTransition.pushed y) z.ram := by
    rw [← mem]
    exact ((execStack_frame u.regs u.ram).mono fun _ hp => hp.2).trans (kept.mono fun _ hp => hp.1)
  have outside := outsideFromStack ent route kept
  have guards : Frame GuardBytes (traceWith e sig b j).cpu.external z.ram :=
    outside.mono fun _ hp => ⟨hp.input,guard_outside_pre hp i⟩
  have role : Frame RoleBytes (traceWith e sig b j).cpu.external z.ram :=
    guards.mono fun _ hp => .inr hp
  have state : memLoad z.ram (stateCell i) 32 = 1 := by
    rw [state_field]
    exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load _ i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec ent.origin.runnable))
  have ret := (fr.load (n := 64) returnKept).trans f.afterPush.ret.read
  apply (safe reply ret state
    (by rw [h.value]; exact nb)).weaken
  rintro x ⟨sched,eq⟩
  rw [h.value] at eq
  refine ⟨sched,?_,?_⟩
  · rw [eq]
    apply answer_write
    intro t ht
    have word := (f.afterPush.words t ht).frame fr ((savedKept i).sub (8*t) 8 (by omega)).byte
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  · rw [eq]
    have ra := rax_nat i
    refine Frame.afterWrite _ _ _ outside (by omega) ?_
    intro p hp lo hi
    apply hp.2.1.1
    unfold Window
    rw [procTF_nat]
    omega

def Saved (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) (t : Nat) (c : PlatformState) : Resume.Post := fun l d =>
  t + 14 ≤ l ∧ ScheduledAnswer w e (traceWith e sig b) j i c.cpu.GPR[0] d ∧
    RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i c.cpu.GPR[0] l d ∧
    Frame (UserState.Reads i) c.cpu.external d.cpu.external ∧ Unmodified w e sig b j i ip l d

theorem replyPlan (safe : ProcessFilePool.SafeReply)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (h : ReplyAt claim w e sig b j i ip t c) :
    Resume.PlanCost e sig (Framed.ExecReply.Tick w e sig) 14 t c (Saved w e sig b j i ip t c) := by
  obtain ⟨k,a,u,pre,ent,len,span,route,pool,sel,z,v,mt,out,nb,_,kept⟩ := h
  have value : c.cpu.GPR[0] = v := by
    change (view c).regs[0] = v
    rw [mt.regs,out.value]
  have cert := replyProof safe ent route out kept nb
  apply (Framed.ExecReply.follow (k := t) (sig := sig) call.env sel cert mt).history.weaken
  rintro l d ⟨ticks,hi,selected,_,dk,x,⟨sch,words,fr⟩,same⟩
  have path := ticks.map (Q := Framed.Step w e sig) fun _ _ _ _ _ hit => hit.1
  have total := fr.trans (same.mem.mono fun _ hp => hp.1)
  have answer : ScheduledAnswer w e (traceWith e sig b) j i c.cpu.GPR[0] d := by
    rw [value]
    exact ⟨selected,dk.ordinary (span.data.ordinary ent.data),
      ⟨same.pc.trans sch.pc,by rw [same.regs,sch.sp],by rw [same.regs,sch.tf],
        (same.mem.load SlotModel.SysTransition.retInside).trans sch.ret⟩,words.transfer same.mem,
      total.mono fun _ hp => ⟨hp.input,guard_outside_pre hp i⟩⟩
  have all := span.refusal entry.here.boot.1 path
  refine ⟨hi,answer,mixedAnswerReady entry call pre ent all answer total (by omega),
    replyReads call.env entry.here.boot.1 path i,readFrame i total,?_⟩
  exact ticks.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains
    (traceWith e sig b j).cpu.external y.cpu.external) pool
    (fun _ _ _ _ old _ hit => old.trans hit.2.2)

theorem savedBeforeUser (safe : ProcessFilePool.SafeReply)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (h : ReplyAt claim w e sig b j i ip t (traceWith e sig b t))
    (cov : CoveredPrefix e sig b t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, m ≤ l ∧ Saved w e sig b j i ip t (traceWith e sig b t) m d := by
  obtain ⟨m,d,_,bound,ans⟩ := KeyHandoff.before_user (replyPlan safe entry call h).toPrefix rfl cov
    (fun hit => hit.1.1.1.1.request.kernel.priv.1) le user
  exact ⟨m,d,bound,ans⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec
