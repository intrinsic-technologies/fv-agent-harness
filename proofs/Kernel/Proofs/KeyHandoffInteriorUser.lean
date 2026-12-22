import Kernel.Proofs.KeyHandoffInteriorPlan
import Kernel.Proofs.UserRunOwner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

open SlotModel.SysTransition (IssuedCall)

def ResidualPaths : Prop :=
  ∀ {w e sig b k x i}, RunSecurity.At Assembly.ExecutionInvariant w e sig b k x →
    Assembly.User w e sig b k x i → UserRun.Remaining i e (raiseSignal (sig k) x) →
    @UserInstr.PathReplay (bindAt e (raiseSignal (sig k) x)) i
      (UserRun.fetchInput (input e (raiseSignal (sig k) x)))

theorem ResidualPaths.step (decode : ResidualPaths)
    (h : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) (src : Assembly.User w e sig b k x i) :
    UserRun.Step w e sig b k x i := by
  have here : Resume.Boundary (RunPrefix (RunCold.InPhase Assembly.Active)) w e sig b k x :=
    ⟨h.boot,h.covered,h.state,h.inv,h.intact,h.cfg⟩
  rcases src.cpu.stepCases here src.system.tables with done | rem
  · exact done
  · exact src.cpu.step here fun _ => decode h src rem

structure Transfers : Prop where
  call : ∀ {w e sig b k x i n ip}, RunSecurity.At Assembly.ExecutionInvariant w e sig b k x →
    Assembly.User w e sig b k x i → UserRun.Step w e sig b k x i →
    IssuedCall w e sig b k i n ip → KernelPath e sig (k+1) (traceWith e sig b (k+1))
  fault : ∀ {w e sig b k x i y o}, RunSecurity.At Assembly.ExecutionInvariant w e sig b k x →
    Assembly.User w e sig b k x i → UserRun.Step w e sig b k x i →
    UserRun.Transition w e sig b k x i y o → UserRun.AtTrap w sig (k+1) i y →
    KernelPath e sig (k+1) y

theorem path_of_step (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x)
    (src : Assembly.User w e sig b k x i) (step : UserRun.Step w e sig b k x i)
    (call : ∀ {n ip}, IssuedCall w e sig b k i n ip →
      KernelPath e sig (k+1) (traceWith e sig b (k+1)))
    (fault : ∀ {y o}, UserRun.Transition w e sig b k x i y o →
      UserRun.AtTrap w sig (k+1) i y → KernelPath e sig (k+1) y)
    (cov : CoveredPrefix e sig b (k+1)) :
    KernelPath e sig (k+1) (traceWith e sig b (k+1)) := by
  rcases step.outcome with gap | ⟨y,o,ret⟩
  · rw [← atK.state] at gap
    exact ((covered_succ_iff.mp cov).2 gap).elim
  have actual := (ret.edge.actual atK.state atK.covered).2.1
  rcases ret.route with (user | trap | ⟨_,_,issued⟩) | ⟨z,r,trip⟩
  · rw [actual]
    exact Resume.PrefixPlan.here user.ready.slot.user.cpl
  · rw [actual]
    exact fault ret trap
  · exact call (ret.dispatchCall atK issued src.system.roles
      ⟨src.cpu.ready.slot.root,src.current,src.runnable⟩)
  · rw [actual]
    exact Resume.PrefixPlan.step trip.trip.leave
      (nmi_user_leave trip (atK.cfg.symm ▸ (entry atK.boot).dma)
        (atK.cfg.symm ▸ (entry atK.boot).bar)) trip.post.slot.user.cpl

theorem Transfers.start (next : Transfers) (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x)
    (src : Assembly.User w e sig b k x i) (step : UserRun.Step w e sig b k x i)
    (cov : CoveredPrefix e sig b (k+1)) :
    KernelPath e sig (k+1) (traceWith e sig b (k+1)) :=
  path_of_step atK src step (fun call => next.call atK src step call)
    (fun ret trap => next.fault atK src step ret trap) cov

end Kernel.Proofs.Direct.KeyHandoff
