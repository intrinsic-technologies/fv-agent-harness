import Harness.Proofs.Guarantees.ToolsNonFileFramesPollFresh
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollParked
import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.Guarantees.ClosureLaunch
import Kernel.Proofs.ProcessSwitchPoll
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessPipeFreshDispatch
import Kernel.Proofs.ProcessPipeCallFrame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Guarantees Kernel.Proofs.Direct

namespace PollReturn
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit ProcessSwitch RunGuardCold.Fresh
open SlotModel.SysTransition (IssuedCall AnswerWords)
open SlotModel.Borrow.Poll (AtIssue issueReads issueStart)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j l t n : Nat} {ip : Addr}

local notation "run" => Kernel.Spec.Execution.traceWith e sig b
local notation "checked" => traceWith e sig b

private theorem reply (cuts : ImageCuts) (origin : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (num : ProcessView.nr checked j = 30)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (actual : checked t = c) (atC : CoveredPrefix e sig b t)
    (long : j+1+1 ≤ t) (hi : t ≤ l) (rp : RepliedW w e sig b j i ip t c)
    (done : AtIssue checked j i c) : AtIssue checked j i (checked l) := by
  have nr : regRax (checked j).cpu = 30 := BitVec.eq_of_toNat_eq num
  have user := (ProcessBoundary.visit origin.here.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  have physical := handlerEntry origin
  have chk := (origin.log.user origin.src.user.cpu.ready.slot.user.cpl).1
  by_cases block : (view c).regs[0] = kBlock
  · have ready := rp.blocked origin.here origin.src chk call (cost := 1) (by decide) long
      (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide) block
    obtain ⟨m,d,lo,upper,_,_,park,saved,fr⟩ := byUser (blockWideTrace call.start rp ready)
      (fun s => s.raw.kernel.priv.1) actual atC hi user
    refine parked (ip := ip) cuts park ⟨t,?_,saved,?_⟩ (by omega) upper cov next num
    · rw [actual]
      exact done
    rw [actual]
    exact fr.reads _
  have ans := VisitWrite.replyPlan (sig := sig) (l := t) call.env rp.reply rp.top
    rp.state block rp.ready rp.kernel
  obtain ⟨m,d,lo,upper,_,_,out⟩ :=
    byUser ans (fun s => s.1.1.kernel.priv.1) actual atC hi user
  obtain ⟨⟨r,ready⟩,_⟩ := VisitPoll.answerStop physical call nr rp (cost := 1) (by decide) long out
  obtain ⟨_,a,_,ent,_,_,keep,_,_,_,words⟩ := rp.route
  obtain ⟨path,_,_,_,_,_,z,_,tram,mt⟩ := out
  have frame : Frame (FreshKeepW i) (checked j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keep
  have tail := VisitWrite.replyKeep tram mt
  have guards := FreshKeepW.guards (frame.trans (tail.mono fun _ hp => hp.1))
  have current : AnswerWords i (view (checked (j+1))) (view c).regs[0] d.cpu.external := by
    have written : AnswerWords i (view a) (view c).regs[0] z.ram := by
      rw [tram]
      exact SlotModel.SysTransition.answer_write words _
    intro q hq
    have word := (written.transfer mt.mem) q hq
    rw [show (view a).regs = (view (checked (j+1))).regs from ent.regs] at word
    exact word
  obtain ⟨_,prior⟩ := ready.words
  have result := current.result.read.symm.trans prior.result.read
  rw [result] at current
  have wait : Waiting w e sig b j i ip r 1 t d := by
    refine ⟨⟨call.start,current,ProcessRun.role_eq (off := 692)
      (guards.mono fun _ hp => .inr hp) i (by decide) (by decide),ready.runnable,ready.peers.mode⟩,?_⟩
    rw [actual]
    exact ProcessPipeCall.replyReads call.env origin.here.boot.1 path tram mt i
  obtain ⟨z,land,reads,_⟩ := cuts.answerReturns wait ready (by omega) upper cov next
  rw [actual] at reads
  rw [land.actual]
  exact issueReads done (origin.src.user.cpu.ready.slot.image.slots i) reads

theorem pollAtNext (cuts : ImageCuts) (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next run i j l) (issue : ProcessView.Call pin run i j)
    (num : ProcessView.nr run j = 30) : AtIssue run j i (run l) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have atJ := sim.state (cov.mono (Nat.le_of_lt next.order))
  unfold AtIssue
  rw [atJ,sim.state cov]
  unfold ProcessView.nr at num
  rw [atJ] at num
  have nr : regRax (checked j).cpu = 30 := BitVec.eq_of_toNat_eq num
  obtain ⟨origin,_,ip,call⟩ := ProcessBoundary.issued boot (cov.mono next.order) issue
  have entry := handlerEntry origin
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨c0,first⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => VisitPoll.routedPoll o nr
  obtain ⟨u,h,ju,hi,span,_,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser first (fun s => s.priv) rfl entry.here.covered next.order user
  have cut := entry.cut span
  have route : ProcessPipeCall.DispatchRoute w e sig b j i ip u h :=
    ⟨k,a,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have args := ProcessPipeCall.freshArguments ent.origin fresh hd mt
  rw [nr] at hd
  have start := VisitPoll.prepare entry.src call cut hm pre ent hist rd kc kp fresh hd mt
  obtain ⟨nb,plan⟩ := VisitPoll.bodyExact (sig := sig) (l := u) b call.env boot.1 start
  obtain ⟨t,z,ut,tl,ticks,actual,stage⟩ :=
    byUser plan (fun s => s.1.1.1.1.1) cut.actual cut.covered hi user
  have stopped := (ticks.traced cut.actual cut.covered).1
  have rp := VisitPoll.replyOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks stage.1
  have stack : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  have pam := SlotModel.Borrow.Poll.PollAt.masked (w := w) boot.1 start.args
  have att := SlotModel.Borrow.Poll.attempt boot.1 stack start.pages pam.buf pam.cnt stage
  have before := issueReads (issueStart checked j i) (origin.src.user.cpu.ready.slot.image.slots i)
    (c := h) (route.reads origin call i)
  exact reply cuts origin call num cov next actual stopped (by omega) tl rp (att.extend args num before)

end PollReturn

open Harness.Spec.Runtime JobChannel.HTTPS.Agent

theorem nonFilePollFrame : AfterStart fun r k n =>
    ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
      ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
      ¬ ProcessView.Files.Number (r.state j) i → ProcessView.nr r.state j = 30 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i) := by
  intro r _ _ k n _ cov i j l _ hi next call _ _ number
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have issued : ProcessView.Call pin r.state i j := by
    rw [pin_eq_pinned]
    exact call
  exact PollReturn.pollAtNext Harness.Proofs.Headline.closeLaunchAtBoot.1 boot
    (cov.mono hi) next issued number

end Harness.Proofs.ProcessWorkspace.StartView
