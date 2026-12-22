import Kernel.Spec.Guarantees.Security
import Kernel.Spec.Guarantees.Arrivals

namespace Kernel.Spec.Guarantees

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.PacketFilter Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement

def IngressNoninterference (art : KernelArtifact)
    (accept : InitialWorld → ByteArray → Bool) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule)
    (rx' : Nat → Option ByteArray) (n : Nat) (b₀ : PlatformState),
    Booted art w env b₀ →
    SameRxHandling (accept w) env.nicInput env.rxFrames rx' →
    CoveredPrefix env sig b₀ n →
    MatchedBoundary env b₀ { env with rxFrames := rx' } b₀ sig n ∧
    ∀ k < n,
      SameOutputs (obsWith env sig b₀ k) (obsWith { env with rxFrames := rx' } sig b₀ k)

structure InterruptRobustness (art : KernelArtifact) (prof : InterruptProfile) : Prop where
  wellFormed        : prof.WellFormed art.layout
  safety            : InterruptSafety art
  egress            : NetworkEgressContainment art
  transmitAuthority : TransmitAuthority art
  masking           : InterruptMasking art
  nmiOnOwnStack     : NmiOnOwnStack art prof
  nmiReturns        : NmiReturns art prof
  finiteNmiProgress : FiniteNmiProgress art

/-- Not claimed: `allowedIngressFrame` checks only L2/L3/L4 header addresses and checksums, so
not receive-sender provenance, TLS, or replay protection. Rejected frames are compared against
equal-length rejected frames, not against silence. Cache, speculation and timing side channels and
preemption fairness are not modeled. -/
structure IngressRobustness (art : KernelArtifact) (prof : InterruptProfile) : Prop where
  interrupts : InterruptRobustness art prof
  ingress    : IngressNoninterference art (fun w => allowedIngressFrame (effectiveCfg art w.deviceMac))

end Kernel.Spec.Guarantees
