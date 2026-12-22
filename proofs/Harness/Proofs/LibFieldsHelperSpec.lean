import Harness.Proofs.LibFieldsStoreSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open _root_.Harness.Spec.ServiceSlot (SlotCPU pcAt)
open _root_.Harness.Spec.ServiceSecurity (streamAddr)
open Kernel.Spec.Machine (gpr memLoad)
open X86.Machine

def Apart (s : SlotCPU) (lo hi : Nat) : Prop :=
  ∀ (o : Object) (off : Nat), off ∈ o.tracked → o.current s →
    hi ≤ (o.addr off).toNat ∨ (o.addr off).toNat + 8 ≤ lo

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
