import Kernel.Spec.Platform
import Lean
import Harness.Proofs.IrqSimulation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware

variable {L : LayoutConfig} {e : PlatformEnv} {s : PlatformState} {mem : Ram}

def eraseIst2Ram (m : Ram) : Ram :=
  m.filter fun a _ => !(decide (0x1208fd8 ≤ a.toNat ∧ a.toNat < 0x1209000))

def eraseIst2 (s : PlatformState) : PlatformState :=
  {s with cpu := {s.cpu with external := eraseIst2Ram s.cpu.external}}

def OffIst2 (e : PlatformEnv) (s : PlatformState) : Prop :=
  ∃ t, (processor e (eraseIst2 s)).1 = some (.next t)

end JobChannel.HTTPS.Agent.Low
