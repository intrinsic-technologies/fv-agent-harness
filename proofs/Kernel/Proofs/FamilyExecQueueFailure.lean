import Kernel.Proofs.AssemblyExecReply
import Kernel.Proofs.FamilyExecCommitEpilogue
import Kernel.Proofs.VisitRefusalFramed
import Kernel.Proofs.AssemblyQueueCut
import Kernel.Proofs.RunServiceExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun.DenialVisit (QueueCut)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry AtSchedule ScheduledAnswer
  GuardBytes stateCell state_field rax_nat answer_write Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l : Nat} {ip v : Addr} {u z : View}

theorem refusalReplyQ (ent : AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) (h : Refused u.regs z.ram v z)
    (kept : Frame PreKept (execStack u.regs u.ram) z.ram) (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    SysTransition.Driver.Framed.Safe.Proof 14 z (AnswerModel (traceWith e sig b) j i v) := by
  obtain ⟨y,f,keep,mem⟩ := route.fresh
  have reply : Reply i z := ⟨h.pc,h.sp,
    h.bx.trans ((keep 3 (by decide) (by decide)).trans f.bx),
    h.stride.trans ((keep 15 (by decide) (by decide)).trans f.stride)⟩
  have fr : Frame ReplyKeep (SysTransition.pushed y) z.ram := by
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
  apply (SlotModel.VisitRefusal.Framed.Safe.Reply.nonblocking reply ret state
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

theorem refusalScheduleQ (ent : AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) (h : AtRefusal u.regs v z)
    (kept : Frame PreKept (execStack u.regs u.ram) z.ram) (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    SysTransition.Driver.Framed.Safe.Proof 23 z (AnswerModel (traceWith e sig b) j i v) := by
  apply AvoidCert.bind (k := 14) (Family.ExecFramed.refuse h)
  intro x out
  have same := out.ram
  exact refusalReplyQ (z := x) (v := v) ent route (by rw [same]; exact out) (by rw [same]; exact kept) nb

omit [Kernel.Proofs.NetworkConfig] in
theorem refusalFrames {m r : Ram}
    (fr : Frame (fun p => Inputs p ∧ outsidePre i p) m r) :
    Frame RunService.DriverWord m r ∧ Frame EgressRun.TxIndices m r := by
  have safe (p : Addr) (hp : 0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec) :
      Inputs p ∧ outsidePre i p := by
    refine ⟨.inl (.inl (by omega)),?_⟩
    unfold outsidePre SysTransition.OutsideCall Direct.Schedule.OutsideTF ExecPreScratch Window
    rw [procTF_nat]
    have := i.isLt
    omega
  refine ⟨fr.mono fun p hp => safe p (RunService.DriverWord.range hp),fr.mono ?_⟩
  intro p hp
  apply safe
  unfold EgressRun.TxIndices Window at hp
  omega

theorem refusalPlanQ (he : EnvValid c6iMetalLayout e) (ent : AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) (h : AtRefusal u.regs v z)
    (kept : Frame PreKept (execStack u.regs u.ram) z.ram) (nb : v ≠ KernelObjects.Dispatch.kBlock)
    (sel : Selected w e i c) (data : UserAccess.OrdinaryData c.cpu) (mt : Direct.Matches z (view c)) :
    Resume.PlanCost e sig (SysTransition.Driver.Framed.Step w e sig) 23 l c (fun t d =>
      ScheduledAnswer w e (traceWith e sig b) j i v d ∧
      Frame (fun p => Inputs p ∧ outsidePre i p) (traceWith e sig b j).cpu.external d.cpu.external ∧
      Frame RunService.DriverWord c.cpu.external d.cpu.external ∧
      Frame EgressRun.TxIndices c.cpu.external d.cpu.external ∧
      (Booted pin w e b → QueueCut e sig b l c → QueueCut e sig b t d)) := by
  apply (SysTransition.Driver.Framed.follow (k := l) (sig := sig) he sel
    (refusalScheduleQ ent route h kept nb) mt).history.weaken
  rintro t d ⟨path,_,selected,_,dk,x,⟨sch,words,fr⟩,same⟩
  have total := fr.trans (same.mem.mono fun _ hp => hp.1)
  have initial := (outsideFromStack ent route kept).trans (mt.mem.mono fun _ hp => hp.1)
  have interval : Frame (fun p => Inputs p ∧ outsidePre i p) c.cpu.external d.cpu.external :=
    fun p hp => (total p hp).trans (initial p hp).symm
  obtain ⟨driver,indices⟩ := refusalFrames interval
  refine ⟨⟨selected,dk.ordinary data,
    ⟨same.pc.trans sch.pc,by rw [same.regs,sch.sp],by rw [same.regs,sch.tf],
      (same.mem.load SysTransition.retInside).trans sch.ret⟩,words.transfer same.mem,
    total.mono fun _ hp => ⟨hp.input,guard_outside_pre hp i⟩⟩,total,driver,indices,?_⟩
  intro hb cut
  exact cut.quiet hb path (fun step => (SysTransition.Driver.Framed.Step.guarded step hb.1).toQuietCpu) driver indices

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
