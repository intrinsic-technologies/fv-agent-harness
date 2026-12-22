import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.HighMainCertSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ProtectedToSyscall : Prop :=
  ∀ {p : Code.Port} {s : Slot.CPU}, At s p.top → p.ready s →
    p.used s < (p.limit s).toNat →
      ∃ a, ProtectedPath s a p.site ∧ Code.Port.Args p s a

def ProtectedEnter : Prop :=
  ∀ {s : Slot.CPU} (p : Code.Port), At s (p.site + 2) →
    ∃ t, ProtectedPath s t p.check ∧
      gpr t = match p with
        | .requestData => setReg (gpr s) 13 1
        | _ => gpr s

def ProtectedGuard : Prop :=
  ∀ {p : Code.Port} {s : Slot.CPU}, At s p.check →
    ∃ t, ProtectedPath s t (Code.guarded s p.abort p.add) ∧ gpr t = gpr s

def ProtectedCount : Prop :=
  ∀ {p : Code.Port} {s : Slot.CPU}, At s p.add →
    ∃ t, ProtectedPath s t (if (p.total s).toNat < (p.limit s).toNat then p.top else p.done) ∧
      gpr t = setReg (gpr s) p.index ((p.total s).setWidth 64)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
