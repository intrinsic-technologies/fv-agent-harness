import Harness.Proofs.ProcessScrubEvidence

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.Broker.Linked.Binary (PutByte)
open Kernel.Spec.Machine
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio (Projection)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def AccessStore (r : KernelRun) (a j : Nat) : Prop :=
  ∃ i, a < i ∧ i < j ∧ serviceArrival r i ServiceSite.erase = true ∧
    ∃ entry s u : SlotCPU, Projection (slotCpu r (i+1)) entry ∧
      gpr entry 7 = access ∧ Projection (slotCpu r j) s ∧ Projection (slotCpu r (j+1)) u ∧
      ∃ n < accessSize, PutByte s u 0x18db (bump access n) 0

def UserWrites : Prop :=
  AtVisits fun r k t =>
    ∀ a, k ≤ a → a < t → serviceArrival r a ServiceSite.pageConsumed = true →
      ∀ j, a < j → j < t → serviceUser r j = true → serviceUser r (j+1) = true →
        AccessStore r a j ∨
          ∃ s u : SlotCPU, Projection (slotCpu r j) s ∧ Projection (slotCpu r (j+1)) u ∧
            Code.PreservesPrivate s u

def GapWrites : Prop :=
  AtVisits fun r k t =>
    ∀ a, k ≤ a → a < t → serviceArrival r a ServiceSite.pageConsumed = true →
      ∀ i j, a < i → i < j → j ≤ t → serviceUser r i = true →
        serviceUser r (i+1) = false → (∀ l, i < l → l < j → serviceUser r l = false) →
        Code.PreservesPrivate (slotCpu r i) (slotCpu r j)

end Harness.Proofs.ProcessScrub
