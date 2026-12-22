import Harness.Proofs.ProcessTransportHighSysMoveSpec
import Harness.Proofs.ProcessTransportHighSysSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Enter : Prop :=
  ∀ {s : Slot.CPU} (p : Code.Port), At s (p.site + 2) →
    ∃ t, CertPath s t p.check ∧
      gpr t = match p with
        | .requestData => setReg (gpr s) 13 1
        | _ => gpr s

def Guard : Prop :=
  ∀ {p : Code.Port} {s : Slot.CPU}, At s p.check →
    ∃ t, CertPath s t (Code.guarded s p.abort p.add) ∧ gpr t = gpr s

def Count : Prop :=
  ∀ {p : Code.Port} {s : Slot.CPU}, At s p.add →
    ∃ t, CertPath s t (if (p.total s).toNat < (p.limit s).toNat then p.top else p.done) ∧
      gpr t = setReg (gpr s) p.index ((p.total s).setWidth 64)

def PortRequest : Prop :=
  ∀ {p : Code.Port} {s a : Slot.CPU}, At a p.site → Code.Port.Args p s a →
    p.used s < (p.limit s).toNat → Slot.Area (p.base s) (p.limit s).toNat →
    (p.fd = 0 → Launch.Machine.textEnd ≤ (p.base s).toNat) → HighSys.Request p a

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
