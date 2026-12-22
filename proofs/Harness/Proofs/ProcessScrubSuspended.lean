import Harness.Proofs.ProcessScrubEvidence
import Harness.Proofs.ProcessTransportCursorBoundary

set_option autoImplicit false

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport (Boundary)
open JobChannel.Startup
open Kernel.Spec.Machine Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Call Away nr output Buffer)
open Kernel.Spec.Layout
open X86.Machine (PhysicalMemory)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

/-- Calls permitted after the service has consumed the startup page. The
initial token read can change private bytes and is excluded here. -/
def Allowed (r : KernelRun) (i : Nat) : Prop :=
  Call large r.state 0 i → nr r.state i ∈ [0,1,25,32,33,34,35]

def SuspendedBytes : Prop :=
  AtVisits fun r k t =>
    ∀ i, k ≤ i → i < t → User r.state i 0 → ¬ User r.state (i+1) 0 →
      Away r.state 0 i t → Allowed r i →
      ∀ x, (c6iMetalLayout.slotRange 0).contains x →
        (Call large r.state 0 i → ¬ output (r.state i) 0 x) →
        PhysicalMemory.read (r.state t).cpu.external x =
          PhysicalMemory.read (r.state i).cpu.external x

def WriteArea (ptr : Word) (n : Nat) : Prop :=
  Window.Span Slot.pages ptr.toNat n ∧ Code.apart ptr n

def Destinations (s : SlotCPU) : Prop :=
  (gpr s 0 = 0 → WriteArea (gpr s 6) (gpr s 2).toNat) ∧
  (gpr s 0 = 32 → WriteArea (gpr s 6) 16) ∧
  (gpr s 0 = 33 ∨ gpr s 0 = 35 → WriteArea (gpr s 7) (gpr s 6).toNat)

def Issued : Prop :=
  AtVisits fun r k t =>
    ∀ i, k ≤ i → i < t → User r.state i 0 →
      (∀ a, k ≤ a → a < i → serviceArrival r a ServiceSite.pageConsumed = true → Allowed r i) ∧
      (Call large r.state 0 i → ∃ s, Boundary r i s ∧ Destinations s)

end Harness.Proofs.ProcessScrub
