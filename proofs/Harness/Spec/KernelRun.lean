import Harness.Spec.Deployment
import Harness.Spec.KernelCompat

set_option autoImplicit false
namespace Harness.Spec.Runtime
open Harness.Spec.KernelCompat
open Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

abbrev deploymentDestination [deployment : Harness.Spec.Deployment] := deployment.destination

abbrev large [deployment : Harness.Spec.Deployment] := configured deployment.destination

structure Run (a : KernelArtifact) where
  world : InitialWorld
  env : PlatformEnv
  initial : PlatformState
  signals : SignalSchedule
  boot : Booted a world env initial

variable {a : KernelArtifact}

def Run.state (r : Run a) := traceWith r.env r.signals r.initial
def Run.obs (r : Run a) := obsWith r.env r.signals r.initial
abbrev Run.Covered (r : Run a) := CoveredPrefix r.env r.signals r.initial

theorem Run.state_eq (r : Run a) (h : r.signals = noSignals) :
    r.state = traceState r.env r.initial := by
  rw [Run.state, h]
  rfl

theorem worldPolicy [deployment : Harness.Spec.Deployment] (r : Run large) :
    r.world.netCfg = {deployment.destination.filter with nicMac := r.world.deviceMac} :=
  r.boot.1.2.2.1

theorem Run.next (r : Run a) (n : Nat)
    (ok : RetiresAt r.env (steppedWith r.env r.signals r.initial n)) :
    Platform.step r.env (steppedWith r.env r.signals r.initial n) =
      .next (r.state (n+1)) (r.obs n) := by
  obtain ⟨s,o,step⟩ := ok
  change Platform.step r.env (raiseSignal (r.signals n) (runWith r.env r.signals r.initial n).1) =
    .next s o at step
  change Platform.step r.env (raiseSignal (r.signals n) (runWith r.env r.signals r.initial n).1) =
    .next (runWith r.env r.signals r.initial (n+1)).1
      (match Platform.step r.env (raiseSignal (r.signals n) (runWith r.env r.signals r.initial n).1) with
       | .next _ obs => obs | _ => {})
  rw [runWith_succ]
  dsimp only
  rw [step]

end Harness.Spec.Runtime

namespace JobChannel.HTTPS.Agent
abbrev KernelRun [deployment : Harness.Spec.Deployment] := Harness.Spec.Runtime.Run Harness.Spec.Runtime.large
end JobChannel.HTTPS.Agent
