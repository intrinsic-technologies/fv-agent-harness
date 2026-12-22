import Kernel.Proofs.Device

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem step_cfg (env : PlatformEnv) (s : PlatformState) (prev : List StepObs) :
    (match Kernel.Proofs.Checked.Platform.step env s with
    | .next s' o => (s',prev ++ [o])
    | .halted s' => (s',prev)
    | .failed _ s' => (s',prev)).1.nic.cfg = s.nic.cfg := by
  letI : Bindings := mkStepBindings env.staticBindings s.tsc
  unfold Kernel.Proofs.Checked.Platform.step
  generalize cpuStep env s = r
  rcases r with ⟨_ | (_ | ⟨_ | _,_⟩ | _),_⟩ <;> rfl

theorem trace_cfg (env : PlatformEnv) (signals : SignalSchedule) (s : PlatformState) (i : Nat) :
    (traceWith env signals s i).nic.cfg = s.nic.cfg := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (runWith env signals s i).1.nic.cfg = _ at ih
    change (runWith env signals s (i+1)).1.nic.cfg = _
    rw [runWith_succ]
    generalize runWith env signals s i = r at ih ⊢
    obtain ⟨z,prev⟩ := r
    exact (step_cfg env (raiseSignal (signals i) z) prev).trans
      ((congrArg NicState.cfg (raised_fields (signals i) z).1).trans ih)

end Kernel.Proofs.Direct.RunIngress
