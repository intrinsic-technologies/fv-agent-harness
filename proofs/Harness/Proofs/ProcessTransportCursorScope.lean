import Harness.Proofs.ServiceHttpCpu

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

abbrev AckSite (i : Nat) : Prop :=
  i = 0x9e4 ∨ (0xef7 ≤ i ∧ i < 0xf77) ∨ (0x3f ≤ i ∧ i < 0x64) ∨
    (0x80 ≤ i ∧ i < 0x82) ∨ (0x164 ≤ i ∧ i < 0x190) ∨
    (0x268 ≤ i ∧ i < 0x279) ∨ (0x27b ≤ i ∧ i < 0x27d)

class SiteScope where
  allowed : Nat → Prop
  ack : ∀ i, AckSite i → allowed i

instance (priority := low) SiteScope.all : SiteScope :=
  ⟨fun _ => True, fun _ _ => trivial⟩

@[instance_reducible] def SiteScope.ackOnly : SiteScope := ⟨AckSite, fun _ h => h⟩

macro "transport_allowed" : tactic => `(tactic| (
  first
  | exact True.intro
  | exact SiteScope.ack _ (by decide)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
