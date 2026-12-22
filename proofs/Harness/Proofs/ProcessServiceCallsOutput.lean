import Harness.Proofs.ProcessTransportCursorBoundary
import Harness.Proofs.ServiceKeyRegions

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Output (ptr : BitVec 64) (n : Nat) : Prop :=
  Window.Span Slot.pages ptr.toNat n ∧ Code.apart ptr n ∧
    0x10002f280 ≤ ptr.toNat ∧ (ptr.toNat + n ≤ 0x100160130 ∨ 0x100160390 ≤ ptr.toNat)

def Destinations (s : Slot.CPU) : Prop :=
  (gpr s 0 = 0 → Output (gpr s 6) (gpr s 2).toNat) ∧
  (gpr s 0 = 32 → Output (gpr s 6) 16) ∧
  (gpr s 0 = 33 ∨ gpr s 0 = 35 → Output (gpr s 7) (gpr s 6).toNat)

def Issue (r : KernelRun) (j : Nat) : Prop :=
  Call large r.state 0 j → nr r.state j ∈ [0, 1, 25, 32, 33, 34, 35] ∧
    ∃ s, Boundary r j s ∧ Destinations s

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
