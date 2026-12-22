import Harness.Proofs.IrqReleaseSession
import Harness.Proofs.IrqReleaseOpening
import Harness.Proofs.IrqPipeReplay

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.Unified

open Harness.Spec.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open X86.Machine _root_.JobChannel.Harness Disclosure
open Low (ScheduledKernel)
open Low.Irq (View expandedTape)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {ρ σ : Type} {d : Device.Driver σ} {tls : Engine ρ AppInput}
  {z : ρ} {v : View} {k n : Nat} {x : Session} {log : Pipes.Tape}

structure InterruptSession (d : Device.Driver σ) (tls : Engine ρ AppInput) (z : ρ)
    (v : View) (k n : Nat) (x : Session) (log : Pipes.Tape) : Prop where
  run : x.run = v.real
  start : x.start = v.cut k
  extent : x.steps = v.cut (k+n) - v.cut k
  first : FirstCutBundle x.run x.start x.outcome
  service : ServiceSteps x.run x.start x.steps x.edition x.trace (expandedTape v k log)
  inputs : Device.Inputs d x.run x.start x.steps (expandedTape v k log) (Privacy.pulses tls z x.tape)
  image : x.run.world.elfController = Controller.Built.image x.edition
  walk : ∃ cpu signals,
    Gate.Steps (Core.start x.run x.start x.edition) cpu (scheduledPrelude x image) ∧
    Low.Irq.CompiledWalk v k log n 0 cpu signals

end JobChannel.HTTPS.Agent.Unified
