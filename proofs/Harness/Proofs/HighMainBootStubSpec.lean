import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.ProcessTransportPollClockCert
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedStubIn (zone : SiteScope) : Prop :=
  ∀ {s t : Slot.CPU} {i j n : Nat} {vs : List Word},
    Saved s i (n+6) vs → Pushed s t 0x164 (pcAt j) →
    Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → ProtectedOffset j →
    ∃ a, ClockCall s t a j ∧ ProtectedWalk (zone := zone) t a ∧
      ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {v : Clock.Reading},
        env.syscall a b → Clock.Response a b v →
        ∃ u, CertClockBack (zone := zone) env s a b u j (n+6) vs v ∧
          ProtectedWalk (zone := zone) b u

def ProtectedStub : Prop := ProtectedStubIn SiteScope.all

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
