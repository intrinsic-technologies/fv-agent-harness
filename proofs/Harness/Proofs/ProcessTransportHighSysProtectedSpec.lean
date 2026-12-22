import Harness.Proofs.HighMainCertProtectedSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ProtectedStep : Prop :=
  ∀ {env : Secure.Environment Slot.Mem} {p : Code.Port} {s a b : Slot.CPU} {bs : Bytes},
    Path s a p.site → Code.Port.Args p s a → p.ready s → p.used s < (p.limit s).toNat →
      Code.Port.Trap env a b bs →
        ∃ t, ProtectedPath b t (p.next s bs.length) ∧ Code.Port.Result env p s a b t bs

def ProtectedMove : Prop :=
  ∀ {p : Code.Port} {s : Slot.CPU}, At s p.top → p.ready s →
    p.used s < (p.limit s).toNat →
      ∃ a, ProtectedPath s a p.site ∧ Code.Port.Args p s a ∧
        ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {bs : Bytes},
          Code.Port.Trap env a b bs →
            ∃ t, ProtectedPath b t (p.next s bs.length) ∧ Code.Port.Result env p s a b t bs

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
