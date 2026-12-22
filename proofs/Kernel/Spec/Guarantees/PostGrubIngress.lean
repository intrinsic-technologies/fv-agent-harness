import Kernel.Spec.GrubBoot
import Kernel.Spec.Guarantees.Arrivals
import Kernel.Spec.Guarantees.AwsInterruptProfile
import Kernel.Spec.Guarantees.IngressBytes

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- Not carried to `long_entry`: `Ring3ReadConfined` and `StartupPageConfinement`. That needs a paired
simulation of two boot prefixes whose RAM differs. -/
def PostGrubIngress (pin : KernelArtifact) : Prop :=
  let prof := awsInterruptProfile
  ∀ (w : InitialWorld) (env : PlatformEnv) (l : GrubBoot.Loader) (h : GrubBoot.Hardware)
    (cpu : X86.State Ram) (sig : SignalSchedule) (rx' : Nat → Option ByteArray)
    (n₀ n : Nat) (s : GrubBoot.State) (dev : BootNic),
    w.ValidFor pin.layout pin.netCfg → EnvValid pin.layout env →
    GrubBoot.LongEntry pin l env cpu → l.Valid w env cpu.external → h.Contract →
    GrubBoot.run env h sig { cpu } n₀ = some s →
    s.cpu.RIP = pin.kernelEntryRip →
    bootNic pin.layout w.deviceMac w.nicMmioBase s.cpu.external = some dev →
    let accept := allowedIngressFrame (effectiveCfg pin w.deviceMac)
    SameRxHandling accept (fun k => env.nicInput (s.index + k))
      (fun k => env.rxFrames (s.index + k)) (fun k => rx' (s.index + k)) →
    let env' : PlatformEnv := { env with rxFrames := rx' }
    let actual : PlatformState := {
      cpu := { s.cpu with external := dev.ram },
      nic := dev.nic, tsc := env.clock.sample s.index, stepNum := s.index }
    let rest := shiftSchedule s.index sig
    CoveredPrefix env rest actual n →
    GrubBoot.run env' h sig { cpu } n₀ = some s ∧
    MatchedBoundary env actual env' actual rest n ∧
    ∀ k ≤ n,
      let b := traceWith env rest actual k
      let c := traceWith env' rest actual k
      (∀ i : Fin 16, AgreeOn (pin.layout.slotRange i).contains b.cpu.external c.cpu.external) ∧
      b.cpu.CPL = c.cpu.CPL ∧ b.tsc = c.tsc ∧ ingressNic b.nic = ingressNic c.nic ∧
      b.stepNum = c.stepNum ∧ b.rxCursor = c.rxCursor ∧
      (b.cpu.CPL = 3 ∨ c.cpu.CPL = 3 → { b.cpu with external := c.cpu.external } = c.cpu) ∧
      AgreeOutside (IngressPrivateByte pin prof) b.cpu.external c.cpu.external ∧
      AgreeOn (LiveAcceptedRxByte accept env rest actual k) b.cpu.external c.cpu.external ∧
      (k < n → SameOutputs (obsWith env rest actual k) (obsWith env' rest actual k))

end Kernel.Spec.Guarantees.Definitions
