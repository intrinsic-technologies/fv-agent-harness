import Kernel.Spec.Guarantees.Arrivals
import Kernel.Spec.Guarantees.IngressBytes

namespace Kernel.Spec.Guarantees

open X86.Machine Kernel.Spec.Layout Kernel.Spec.PacketFilter Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement

/-- Not claimed: cryptographic receive-sender provenance, a comparison of rejected arrivals
against silence, RSS hash values or the 40-byte IST2 frame when interrupted inside the RX filter,
and cache, speculation or timing side channels. -/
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

end Kernel.Spec.Guarantees
