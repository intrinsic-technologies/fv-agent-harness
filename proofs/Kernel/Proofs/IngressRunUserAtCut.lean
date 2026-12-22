import Kernel.Proofs.IngressRunAttempt
import Kernel.Proofs.IngressRunBefore
import Kernel.Proofs.RunNmiLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b a : PlatformState} {i k n : Nat} {I : Invariant}
  {P : Check} {Z : Resume.Post}

theorem Reached.checkAt (here : Reached I w e sig b k x)
    (during : RunNmi.During e sig b i a n Z k) (plan : Resume.PlanCost e sig P n i a Z) :
    P k x (traceWith e sig b (k+1)) (obsWith e sig b k) := by
  have path := plan.history.toPrefix.traceThrough during.entry (here.covered.mono during.le)
    (Nat.le_succ_of_le during.le)
    (fun j _ hi _ post => during.unfinished j post.2.1 (Nat.le_of_lt_succ hi) post.2.2)
  rw [← here.actual]
  exact (path.2.2 k during.le (Nat.lt_succ_self _)).2

theorem Context.userAtCut (ctx : Context (RunPrefix I) FilterControl w e rx sig b k x y)
    (cut : RunNmi.Cut w e sig b k x) (user : x.cpu.CPL = 3) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome := by
  have he := ctx.left.initial.2.1
  have kernel : x.cpu.CPL = 0 → False := fun h => by rw [h] at user; contradiction
  cases cut with
  | paging early =>
    have path := RunCold.nextPath ctx.left.initial (RunCold.plan ctx.left.initial sig) RunCold.Finish.text
      (k := k) (fun j le done => early j le (RunCold.exitOfDone done))
    have old : BeforePosts e sig b (k+1) (traceWith e sig b (k+1)) :=
      ⟨Span.map path fun _ _ _ _ _ step => step.cold.rx⟩
    have same := ctx.left.actual.symm.trans ((old.same rx (Nat.le_succ k)).symm.trans ctx.right.actual)
    subst y
    rfl
  | wipe ready cursor atWipe =>
    exact (kernel (ctx.left.checkAt atWipe (EntryRestore.Rep.Wipe.plan he ready cursor)).ring).elim
  | switchRoot h state atSwitch =>
    exact (kernel (ctx.left.checkAt atSwitch (Schedule.switch_plan (SlotModel.kernelHandler he)
      h.ready state h.pc h.src h.target h.stack h.word h.low)).priv.1).elim
  | trapRoot h back seg atSwitch =>
    exact (kernel (ctx.left.checkAt atSwitch (Schedule.trap_switch_plan (SlotModel.Trap.handler he)
      h.ready back seg h.pc h.src h.target h.stack h.word h.low)).priv.1).elim
  | launch _ _ before =>
    exact (before k (Nat.lt_succ_self _) (ctx.left.actual.symm ▸ user)).elim
  | kernel h _ _ => exact (kernel h.core.priv).elim
  | userNmi src take =>
    exact (src.interrupt ctx.leftAt take).checked.attempt.stage_user ctx user
  | user src decode =>
    exact (UserRun.userAvailable src ctx.left.boundary decode).checked.attempt.stage_user ctx user

end Kernel.Proofs.Direct.RunIngress
