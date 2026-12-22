import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Checked.Egress
import Kernel.Proofs.Checked.InterruptSafety
import Kernel.Proofs.Checked.Interrupts
import Kernel.Proofs.Checked.LiveRxByte
import Kernel.Spec.Guarantees.Arrivals
import Kernel.Spec.Guarantees.AwsInterruptProfile

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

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

structure IngressRobustness (art : KernelArtifact) (prof : InterruptProfile) : Prop where
  interrupts : InterruptRobustness art prof
  ingress    : IngressNoninterference art (fun w => allowedIngressFrame (effectiveCfg art w.deviceMac))

def IngressIsolation (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule)
    (rx' : Nat → Option ByteArray) (n : Nat) (b₀ : PlatformState),
    Booted art w env b₀ →
    SameRxHandling (allowedIngressFrame (effectiveCfg art w.deviceMac))
      env.nicInput env.rxFrames rx' →
    CoveredPrefix env sig b₀ n →
    let env' := { env with rxFrames := rx' }
    MatchedBoundary env b₀ env' b₀ sig n ∧
    ∀ k ≤ n,
      let s := traceWith env sig b₀
      let o := obsWith env sig b₀
      let b := s k
      let c := traceWith env' sig b₀ k
      (∀ i : Fin 16, AgreeOn (art.layout.slotRange i).contains b.cpu.external c.cpu.external) ∧
      b.cpu.CPL = c.cpu.CPL ∧
      b.tsc = c.tsc ∧
      ingressNic b.nic = ingressNic c.nic ∧
      b.stepNum = c.stepNum ∧
      b.rxCursor = c.rxCursor ∧
      (b.cpu.CPL = 3 ∨ c.cpu.CPL = 3 → { b.cpu with external := c.cpu.external } = c.cpu) ∧
      AgreeOutside (IngressPrivateByte art prof) b.cpu.external c.cpu.external ∧
      AgreeOn (LiveAcceptedRxByte (allowedIngressFrame (effectiveCfg art w.deviceMac)) env sig b₀ k)
        b.cpu.external c.cpu.external ∧
      (k < n → SameOutputs (o k) (obsWith env' sig b₀ k))

def selectedIngressRobustness : Prop :=
  IngressRobustness Kernel.Proofs.selectedKernel awsInterruptProfile

def selectedIngressIsolation : Prop :=
  IngressIsolation Kernel.Proofs.selectedKernel awsInterruptProfile

end Kernel.Proofs.Checked
