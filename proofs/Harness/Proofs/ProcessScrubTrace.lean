import Harness.Proofs.ProcessScrubSteps
import Harness.Proofs.ProcessScrubSuspended
import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false

namespace Harness.Proofs.ProcessScrub
open Kernel.Spec.Layout (c6iMetalLayout)
open X86.Machine (PhysicalMemory)
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio (Projection)
open Kernel.Spec.Guarantees.ProcessView (Call User nr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Completed (r : KernelRun) (i t : Nat) : Prop :=
  ∃ j, i < j ∧ j < t ∧ serviceArrival r j ServiceSite.postResume = true ∧
    ∃ s u : SlotCPU, Projection (slotCpu r (i+1)) s ∧ Projection (slotCpu r (j+1)) u ∧
      Resident u.external (localBase s) (List.replicate 1408 0) ∧ Scratch u

def Ordinary (r : KernelRun) (k j : Nat) : Prop :=
  serviceUser r j = true → serviceUser r (j+1) = true →
    ∀ a, k ≤ a → a < j → serviceArrival r a ServiceSite.pageConsumed = true →
      serviceArrival r j ServiceSite.pageConsumed = false ∧
        (AccessStore r a j ∨
          ∃ s u : SlotCPU, Projection (slotCpu r j) s ∧ Projection (slotCpu r (j+1)) u ∧
            Code.PreservesPrivate s u)

structure BasicStep (r : KernelRun) (k t j : Nat) : Prop where
  calls : Call large r.state 0 j → nr r.state j ∈ [0,1,25,32,33,34,35] ∨
    (nr r.state j = 36 ∧ (r.state j).cpu.RIP = JobChannel.Startup.pcAt 0x198d ∧
      (r.state j).cpu.GPR[7] = Launch.Machine.keyAddr ∧
      ∀ a, k ≤ a → a < j → serviceArrival r a ServiceSite.pageConsumed ≠ true)
  exited : Call large r.state 0 j → nr r.state j = 25 →
    ∀ l, j < l → l ≤ t → ¬ User r.state l 0
  destination : Call large r.state 0 j → ∃ s, Boundary r j s ∧ Destinations s
  ordinary : Ordinary r k j
  post : serviceArrival r j ServiceSite.post = true → AtCall r t → Completed r j t

def SlotFrame (r : KernelRun) (j : Nat) : Prop :=
  ∀ x, (c6iMetalLayout.slotRange 0).contains x →
    PhysicalMemory.read (r.state (j+1)).cpu.external x =
      PhysicalMemory.read (r.state j).cpu.external x

def Departure (r : KernelRun) (_k j : Nat) : Prop :=
  User r.state j 0 → ¬ User r.state (j+1) 0 → ¬ Call large r.state 0 j →
    (∃ s : Slot.CPU, Boundary r j s ∧
      ((∃ u, ServiceStep s u) ∨ _root_.Harness.Proofs.ProcessSlotTransport.CodeAt s [15,5])) ∨
    SlotFrame r j

structure Step (r : KernelRun) (k t j : Nat) : Prop extends BasicStep r k t j where
  departure : Departure r k j

theorem Step.allowed {r : KernelRun} {k t j : Nat} (step : Step r k t j)
    (call : Call large r.state 0 j) : nr r.state j ∈ [0,1,25,32,33,34,35,36] := by
  rcases step.calls call with ordinary | ⟨token,_⟩
  · exact List.mem_append_left [36] ordinary
  · rw [token]
    decide

theorem Step.afterLaunch {r : KernelRun} {k t j a : Nat} (step : Step r k t j)
    (ka : k ≤ a) (aj : a < j) (seen : serviceArrival r a ServiceSite.pageConsumed = true) :
    Allowed r j := by
  intro call
  rcases step.calls call with ordinary | ⟨_,_,_,early⟩
  · exact ordinary
  · exact (early a ka aj seen).elim

theorem Step.ofFrame {r : KernelRun} {k t j : Nat} (basic : BasicStep r k t j)
    (frame : User r.state j 0 → ¬ User r.state (j+1) 0 → ¬ Call large r.state 0 j →
      SlotFrame r j) : Step r k t j :=
  ⟨basic,fun user left missed => .inr (frame user left missed)⟩

def Cut (r : KernelRun) (k t : Nat) : Prop :=
  AtCall r t →
    ∃ a, k ≤ a ∧ a < t ∧ serviceArrival r a ServiceSite.pageConsumed = true ∧
    ∃ s : SlotCPU, Projection (slotCpu r t) s ∧ Scratch s ∧
      (Pipe r a t s ∨ ∃ rc, Code.Exit s rc)

def Observed : Prop :=
  AtVisits fun r k t => (∀ j, k ≤ j → j < t → Step r k t j) ∧ Cut r k t

theorem Observed.departure (trace : Observed) : AtVisits fun r k t =>
    ∀ i j, k ≤ i → i < j → j ≤ t → Departure r k i := by
  intro r ed pin k t first kt cov lib i j ki ij jt
  exact ((trace r ed pin k t first kt cov lib).1 i ki (Nat.lt_of_lt_of_le ij jt)).departure

end Harness.Proofs.ProcessScrub
