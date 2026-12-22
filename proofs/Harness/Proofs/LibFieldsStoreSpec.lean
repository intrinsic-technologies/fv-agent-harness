import Harness.Proofs.LibFieldsSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline (mbedCode)
open _root_.Harness.Spec.ServiceSlot (SlotCPU Word)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Broker.Linked
open _root_.Harness.Proofs.ProcessSlotTransport (slotByte)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Respects (s : SlotCPU) (lo hi : Nat) : Prop :=
  ∀ (o : Object) (off : Nat), off ∈ o.tracked → o.current s → ¬ o.writer off s →
    hi ≤ (o.addr off).toNat ∨ (o.addr off).toNat + 8 ≤ lo

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
