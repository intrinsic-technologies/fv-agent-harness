import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def PrimitiveSites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0 0x3f ∧ SiteRange r t 0x64 0x80 ∧ SiteRange r t 0x82 0x164

end JobChannel.HTTPS.Agent.ServiceElf.Transport
