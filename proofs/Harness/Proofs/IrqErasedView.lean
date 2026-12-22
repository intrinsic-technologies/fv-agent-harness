import Kernel.Spec.Platform
import Lean
import Harness.Proofs.IrqCoreMemory
import Harness.Proofs.IrqLocality

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq.Erased
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open JobChannel.HTTPS.Agent.Device
open IrqTransport
open scoped X86.Machine.Hardware

variable {r : JobChannel.HTTPS.Agent.KernelRun} {start n i : Nat} {c : IrqClock r start}

def state (c : IrqClock r start) (i : Nat) := eraseIst2 ((timeline c).state i)

structure Registers (e : PlatformEnv) (s t : PlatformState) : Prop where
  poll : Deferred e s
  fetch : FetchMatches s t

structure Covered (c : IrqClock r start) (n : Nat) : Prop where
  atCut : ∀ i ≤ n, r.Covered (c.cut i) ∧ (timeline c).Aligned i
  off : ∀ i < n, OffIst2 r.env ((timeline c).state i)

def Guard (c : IrqClock r start) := ∀ i, Covered c i →
  state c i ≠ before r (c.hit i) →
  Registers r.env (state c i) (before r (c.hit i)) ∧
    (¬ r.Covered (c.cut (i+1)) → Deferred r.env (before r (c.hit i)))

end JobChannel.HTTPS.Agent.Low.Irq.Erased
