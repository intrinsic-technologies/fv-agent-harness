import Kernel.Proofs.ProcessSwitchImageVmArch
import Kernel.Proofs.ProcessSwitchReady
import Kernel.Proofs.ProcessForkReply
import Kernel.Proofs.AssemblyExecFrontPlan

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.ExecFrames
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer AtDispatchEntry)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExecRoute)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n m l : Nat} {i : Fin 16} {ip v : Addr} {u z : View}

variable [Kernel.Proofs.NetworkConfig]

def Saved (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j l : Nat) : Prop :=
  ∃ t d r, j < t ∧ t ≤ l ∧
    RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i r t d ∧
    ScheduledAnswer w e (traceWith e sig b) j i r d ∧
    Frame (UserState.Reads i) (traceWith e sig b j).cpu.external d.cpu.external

private theorem issueReads (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) :
    Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
      (traceWith e sig b (j+1)).cpu.external := by
  rintro p (slot | page | desc)
  · rw [call.call.result]
    exact SlotModel.SysTransition.callSlot (w := w) entry.here.boot.1 entry.src.user.cpu.conditions.precise
      e (sig j) n ip i p slot
  · exact entry.log.frame p (.inr (.inr (.inl page.1)))
  exact entry.log.frame p (.inr (.inl ⟨desc.1,Nat.lt_of_lt_of_le desc.2 (by decide)⟩))

theorem denied (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 23)
    (closed : Assembly.Slice.ExecClosed i (traceWith e sig b) j) (lt : j < l)
    (user : (traceWith e sig b l).cpu.CPL = 3) : Saved w e sig b i j l := by
  obtain ⟨_,_,plan⟩ := SlotModel.ProcessRun.exec_history_closed call nr closed
  obtain ⟨t,d,_,hi,_,_,out⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.dispatch.priv.1) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,registered,_⟩ := out.commons entry.here.boot entry.src.user chk entry.src.registered
  have len := out.length
  have pick : RunGuardCold.ExecPick w e sig b j n i ip 1 t d :=
    ⟨entry.here,entry.src,out.history,by omega,out,out.conditions,sys,registered,
      out.peers entry.src.peers⟩
  exact ⟨t,d,_,by omega,hi,pick.answer (by decide),out.result,
    (issueReads entry call).trans (out.reads i)⟩

theorem refused (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (path : ExecSpan w e sig b k a m c)
    (slots : Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external)
    (route : ExecRoute i (view a) u) (sel : SlotModel.Selected w e i c)
    (mt : Matches z (view c)) (fail : AtRefusal u.regs v z)
    (nb : v ≠ Kernel.Proofs.KernelObjects.Dispatch.kBlock)
    (kept : Frame PreKept (ProcessRun.execStack u.regs u.ram) z.ram)
    (long : j+1+1 ≤ m) (hi : m ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    Saved w e sig b i j l := by
  have hw : valid w := entry.here.boot.1
  have tail := refusalPlanQ (l := m) call.env ent route fail kept nb sel
    (path.data.ordinary ent.data) mt
  obtain ⟨cov,actual,_⟩ := path.fresh.traced ent.state ent.covered
  obtain ⟨t,d,mt',tl,span,_,answer,fr,_⟩ := ProcessSwitch.byUser tail
    (fun hit => hit.1.1.1.request.kernel.priv.1) actual cov hi user
  have all := path.refusal hw span
  have ready := SlotModel.ProcessRun.Family.mixedAnswerReady entry call pre ent all answer fr (by omega)
  have first := (issueReads entry call).trans (ProcessFiles.pidReads call.env hw pre i)
  have last := ProcessFiles.forkReplyReads call.env hw span i
  refine ⟨t,d,v,by omega,tl,ready,answer,?_⟩
  rintro p (slot | page | desc)
  · exact (last p (.inl slot)).trans ((slots p slot).trans (first p (.inl slot)))
  · have bound := page.1
    have high := i.isLt
    refine fr p ⟨Inputs.tables page.1,?_⟩
    unfold BootPT.area at bound
    unfold outsidePre SlotModel.SysTransition.OutsideCall Schedule.OutsideTF ExecPreScratch Window
    rw [Schedule.procTF_nat]
    omega
  exact (all.tables.fields p desc).trans (first p (.inr (.inr desc)))

theorem Saved.unchanged (saved : Saved w e sig b i j l)
    (call : IssuedCall w e sig b j i n ip) (answers : ProcessSwitch.AnswerReturns w e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ProcessView.Unchanged i (Kernel.Spec.Execution.traceWith e sig b j)
      (Kernel.Spec.Execution.traceWith e sig b l) := by
  obtain ⟨_,_,_,lo,hi,ready,answer,reads⟩ := saved
  have wait := ProcessSwitch.Waiting.answerReady (t := j) call.start answer ready reads
  obtain ⟨_,done,keep,_⟩ := answers wait ready lo hi cov next
  exact done.unchanged (ProcessBoundary.replay ready.boot) (Nat.le_of_lt next.order) keep

end Harness.Proofs.ProcessWorkspace.StartView.ExecFrames
