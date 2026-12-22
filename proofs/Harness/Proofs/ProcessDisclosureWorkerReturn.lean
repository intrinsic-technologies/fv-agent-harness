import Harness.Proofs.ProcessDisclosureDelivery
import Kernel.Proofs.ProcessFilesReply
import Kernel.Proofs.ProcessSwitchAll

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution (traceWith)
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {e : Event} {row : Row} {k n d v : Nat} {ip : Addr} {c : PlatformState}

theorem savedWorkerAnswer
    (returns : ProcessSwitch.AnswerReturns r.world r.env r.signals r.initial)
    (cov : r.Covered e.resume) (next : ProcessView.Next r.state 1 e.issue e.resume)
    (entry : PhysicalEntry LiveQueueVisits r.world r.env r.signals r.initial e.issue 1)
    (call : IssuedCall r.world r.env r.signals r.initial e.issue 1 d ip)
    (before : e.issue < v) (upper : v < e.resume)
    (seen : traceWith r.env r.signals r.initial v = c)
    (rp : RunGuardCold.Fresh.Replied r.world r.env r.signals r.initial e.issue 1 ip v c)
    (value : c.cpu.GPR[0] ≠ kBlock) : Delivered r e v := by
  have boot := entry.here.boot
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have user := next.stop.1
  have resume : r.state e.resume = traceWith r.env r.signals r.initial e.resume := sim.state cov
  rw [resume] at user
  have long : e.issue+1+1 ≤ v := by
    have diff : e.issue+1 ≠ v := by
      intro eq
      have pc : (traceWith r.env r.signals r.initial (e.issue+1)).cpu.RIP = 0x207070 :=
        call.start.origin.pc
      rw [eq,seen] at pc
      exact absurd (pc.symm.trans rp.reply.pc) (by decide)
    omega
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp long value
  have atV := sim.covered.mp (cov.mono (Nat.le_of_lt upper))
  obtain ⟨m,x,le,hi,path,_,pick,res,_⟩ := ProcessSwitch.byUser ans
    (fun s => (s.guarded boot.1).priv) seen atV (Nat.le_of_lt upper) user
  have here : r.state v = c := (sim.state (cov.mono (Nat.le_of_lt upper))).trans seen
  refine Delivered.fresh (r := r) (e := e) (ip := ip) (m := m) (x := x)
    returns ?_ ?_ before (by omega) hi cov next ?_
  · rw [here]
    refine ⟨ProcessSwitch.SavedIssue.pick pick,?_⟩
    rw [seen]
    exact ProcessFiles.replyReads call.env boot.1 path 1
  · rw [here]
    exact pick.ready (by decide) res
  rw [here]
  exact value

end Harness.Proofs.ProcessDisclosure.Capture
