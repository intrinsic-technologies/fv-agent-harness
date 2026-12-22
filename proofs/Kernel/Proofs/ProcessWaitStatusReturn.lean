import Kernel.Proofs.ProcessWaitStatusSchedule
import Kernel.Proofs.ProcessSwitchImageWaitHandlers
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessSwitchReplies

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessWaitStatus
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessSwitch (ImageCuts Stored Waiting AnswerReturns byUser waitStored handlerEntry)
open RunGuardCold.Fresh (FreshKeep)
open RunGuardCold.Fresh.VisitWait (AtHandler BodyTick BodyPost)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

def FreshPlan : Prop :=
  ∀ {w e sig b u i h}, AtHandler w e sig b u i h → restricted w h.cpu.external →
    (i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0) →
    ∃ C m, 0 < m ∧ Resume.PlanCost e sig (BodyTick w e sig b C i) m u h
      (fun t c => BodyPost w e i h t c ∧ Attempt i h c)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j n t l : Nat} {i : Fin 16} {ip : Addr}

private theorem answer (stored : Stored w e sig b j i ip c)
    (reply : RunGuardCold.Fresh.VisitWait.ReplyCost e sig w b 14 t c
      (fun m d => Assembly.Slice.AnswerStop w e sig b j i m d ∧
        NetRun.DenialVisit.Transfer (traceWith e sig b) j m))
    (stride : (view c).regs[15] = SlotModel.Schedule.stride i)
    (actual : traceWith e sig b t = c) (covered : CoveredPrefix e sig b t)
    (lo : j < t) (hi : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (tail : AnswerReturns w e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    Frame (UserState.Reads i) c.cpu.external (traceWith e sig b l).cpu.external := by
  obtain ⟨v,_,env,rep,top,run,ans,rd,kc,out⟩ := reply
  have same := RunGuardCold.Fresh.VisitWait.stride_injective (rep.stride.symm.trans stride)
  subst v
  have plan := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := t)
    env rep top run ans rd kc
  obtain ⟨m,x,tm,ml,_,_,post⟩ := byUser plan (fun s => s.1.1.kernel.priv.1) actual covered hi user
  obtain ⟨⟨r,ready⟩,_⟩ := out post
  obtain ⟨_,held,_⟩ := stored.answer post ready
  have wait : Waiting w e sig b j i ip r 1 t x := by
    refine ⟨held,?_⟩
    rw [actual]
    obtain ⟨path,_,_,_,_,_,_,_,tram,mt⟩ := post
    exact ProcessPipeCall.replyReads env ready.boot.1 path tram mt i
  obtain ⟨z,land,fr,_⟩ := tail wait ready (by omega) ml cov next
  rw [land.actual]
  rw [actual] at fr
  exact fr

private theorem freshReturn (cuts : ImageCuts) (freshPlan : FreshPlan) (retryPlan : RetryPlan)
    (start : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 24)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ReturnedFrame e sig b i j l := by
  have user := next.stop.1
  rw [(ProcessBoundary.replay start.here.boot).state cov] at user
  have entry := handlerEntry start
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) fun o =>
    RunGuardCold.Fresh.VisitWait.routedWait4 o nr
  obtain ⟨u,h,lu,ul,span,_,req,hm,k,d,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered next.order user
  have args := ProcessPipeCall.freshArguments ent.origin fresh hd mt
  rw [nr] at hd
  have atH := RunGuardCold.Fresh.VisitWait.handler entry call pre ent hist rd kc kp fresh hd mt
  have cut := entry.cut span
  have tree := start.src.user.cpu.ready.slot.focus.tree
  have hw := start.here.boot.1
  have issued : Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
      (traceWith e sig b (j+1)).cpu.external := by
    rintro p (slot | page | tab)
    · rw [call.call.result]
      exact SlotModel.SysTransition.callSlot hw start.src.user.cpu.conditions.precise e
        (sig j) n ip i p slot
    · exact start.log.frame p (.inr (.inr (.inl page.1)))
    exact start.log.frame p (.inr (.inl ⟨tab.1,Nat.lt_of_lt_of_le tab.2 (by decide)⟩))
  have keep : Frame (FreshKeep i) d.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have before := issued.trans ((ProcessFiles.pidReads call.env hw pre i).trans
    (SlotModel.ProcessRun.fork_low_reads call.env hw
      (hist.map fun _ _ _ _ _ hit => hit.1.kernel) (FreshKeep.tables keep) i))
  have root (zero : i = 0) (v : Fin 16)
      (act : c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v) : v = 0 := by
    rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
    rw [← Option.some.inj act]
    exact zero
  obtain ⟨C,m,pos,steps⟩ := freshPlan atH hm root
  have body := RunGuardCold.Fresh.VisitWait.bodyPhysical entry cut atH.dev atH.reg req
    atH.back steps.history
  obtain ⟨t,c,ut,tl,sp,_,path,_,post,fr⟩ :=
    byUser body (fun s => s.priv) cut.actual cut.covered ul user
  have stop := entry.cut (span.trans sp)
  have copy := RunGuardCold.Fresh.VisitWait.atReply entry call nr pre ent hist rd kc kp dk fresh
    hd mt atH cut stop path (by omega) post
  obtain ⟨stored,stride⟩ := waitStored call ent fresh hd mt post.1.2
  rcases copy.2 with ⟨ready,_⟩ | ⟨_,_,ans⟩
  · obtain ⟨r,y,jr,rl,park,held,frames⟩ := stored.parked ready (by omega) tl user
    have wait : PipeRetry.Awaiting w e sig b j i ip y := by
      unfold PipeRetry.Awaiting
      rw [(ProcessBoundary.replay start.here.boot).state (cov.mono (Nat.le_of_lt next.order))]
      exact ⟨held,(before.trans (fr.blocked ready.block)).trans (frames.reads i)⟩
    exact parked cuts retryPlan park wait jr rl cov next nr tree
  have after := answer stored ans stride stop.actual stop.covered (by omega) tl user
    (ProcessSwitch.ImageCuts.answerReturns cuts) cov next
  exact fr.finish tree args.ptr before after

theorem frameOfPlans (cuts : ImageCuts) (freshPlan : FreshPlan) (retryPlan : RetryPlan)
    (boot : Booted pin w e b) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (nr : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 24) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Frame i (s j) (s l) (ProcessView.output (s j) i) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have src := sim.state (cov.mono (Nat.le_of_lt next.order))
  obtain ⟨entry,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  unfold ProcessView.nr at nr
  rw [src] at nr
  have number : regRax (traceWith e sig b j).cpu = 24 := BitVec.eq_of_toNat_eq (by
    change (traceWith e sig b j).cpu.GPR[0].toNat = _
    rw [nr]
    rfl)
  dsimp only
  rw [src,sim.state cov]
  have out : ProcessView.output (traceWith e sig b j) i =
      ProcessView.Buffer (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[6].toNat 4 := by
    funext p
    unfold ProcessView.output
    rw [nr]
    rfl
  rw [out]
  exact freshReturn cuts freshPlan retryPlan entry issued number cov next

end Kernel.Proofs.Direct.ProcessWaitStatus
