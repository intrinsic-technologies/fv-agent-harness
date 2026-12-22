import Kernel.Spec.Guarantees.Transport

set_option autoImplicit false

namespace Kernel.Spec.Guarantees

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement

open Transport

/-- Not claimed: what bytes an honest or compromised slot-0 service sends to the allowed
destination or over its controller pipes; TLS, service honesty, receive-sender provenance,
preemption fairness, or cache, speculation and timing channels; which user executable was loaded
into each slot. -/
def NetworkTransportIsolation (art : KernelArtifact) (sig : SignalSchedule) : Prop :=
  let lm := KernelLinkMap.pinned
  art.layout = c6iMetalLayout ∧
  ∀ w env b, Booted art w env b →
    let s := traceWith env sig b
    let o := obsWith env sig b
    Tx.txFramesCounterVal lm b = 0 ∧ Tx.txBytesCounterVal lm b = 0 ∧
    ∀ k, CoveredPrefix env sig b k →
      Transport.stepObligation lm art w env s o (steppedWith env sig b)
        (fun n => storesAt env (steppedWith env sig b n)) k (CoveredPrefix env sig b)

end Kernel.Spec.Guarantees
