import Harness.Spec.KernelCompat
import Harness.Proofs.WitnessSessionActive

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open Harness.Spec.KernelCompat
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Harness.Spec.Runtime Device Low Disclosure

variable {r : KernelRun} {k : Nat}

theorem client_of_idle (idle : Pipes.Changes r k 0 .idle) :
    Client r k 1 Witness.bootTask (atEntry r k).trace := by
  refine ⟨rfl,fun _ _ => .tick,?_⟩
  intro i lt
  have zero : i = 0 := by omega
  subst i
  rw [(idle .reply).1]
  exact List.nil_prefix

theorem prefixes_of_client (kernel : Kernel) (client : Client r k 1 Witness.bootTask (atEntry r k).trace)
    (step : r.Covered (k+1)) {q : Report} (fit : q.Fits r (k+1))
    (tracked : Tracks (driver r q) r 0 (driver r q).init (onWire r k)) :
    ∀ n ≤ k+1, Prefix (driver r q) engine () (atEntry r k) n := by
  intro n le
  have cov := step.mono le
  refine ⟨client.follows.release.restrict (List.take_prefix n _),?_,
    fun i hi => kernel.step r i (cov.mono hi),kernel.accounted r n cov⟩
  rw [Privacy.pulses_take]
  have length : ((onWire r k).take n).length = n :=
    List.length_take_of_le (by rw [wire_length]; exact le)
  have covered : r.Covered ((onWire r k).take n).length := length.symm ▸ cov
  have report : q.Fits r ((onWire r k).take n).length := length.symm ▸ fit.less le
  exact ((tracked.take n).all rfl rfl
    (fun i hi => stepOK kernel r i (covered.mono hi)) report).trans (congrArg _ length)

end JobChannel.HTTPS.Agent.Witness
