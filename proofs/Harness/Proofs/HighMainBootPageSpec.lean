import Harness.Proofs.HighMainBootSpec
import Harness.Proofs.ProcessTransportColdGuard
import Harness.Proofs.ProcessTransportColdStores

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def PageSegment (s t : Slot.CPU) : Prop := BeforePage s t ∧ PageStores s t

theorem TokenPlan.prepend {r : KernelRun} {k : Nat} {s root : Slot.CPU}
    {post : Slot.CPU → Prop} (plan : TokenPlan r k root PageSegment post)
    (head : BeforePage s root) (first : PageStores s root) :
    TokenPlan r k s PageSegment post := by
  have extend {v : Slot.CPU} (seg : PageSegment root v) : PageSegment s v :=
    ⟨BeforePage.join head seg.1,first.join seg.2⟩
  rcases plan with ⟨no,v,tail,run⟩ | ⟨yes,a,issue,tail,call,resume⟩
  · exact .inl ⟨no,v,extend tail,run⟩
  · exact .inr ⟨yes,a,issue,extend tail,call,resume⟩

def LaunchComplete (r : KernelRun) (k : Nat) (root v : Slot.CPU) : Prop :=
  ∃ u, Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3) ∧
    Code.MainEntry root u (pcAt 0x13) ∧
    ∀ addr, Page.parse (Slot.pageOf r k) (r.world.payload 3) = some addr →
      Resident v.external Launch.Machine.dstAddr
        (JobChannel.Network.Fixture.mac (Page.card (Slot.pageOf r k)))

def BootPage : Prop :=
  ∀ {r : KernelRun} {k : Nat} {s root : Slot.CPU}, ColdMain r k s root →
    TokenPlan r k root PageSegment (LaunchComplete r k root)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
