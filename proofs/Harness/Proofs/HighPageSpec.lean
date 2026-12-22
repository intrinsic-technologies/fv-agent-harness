import Harness.Proofs.ProcessTransportColdStores
import Harness.Proofs.ServiceLaunchConsume
import Harness.Proofs.SpecSupport.Network.Fixture

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Launch.Machine (srcAddr dstAddr srcEnd Inputs Consumed Pending ReadResult consumeCode)

def Consume : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {p file : ByteArray},
    Launch.Machine.Frame s 0x18e5 2 [pcAt 0x49b8] →
    (gpr s 6 = srcAddr ∧ gpr s 7 = dstAddr) → Inputs s p →
    srcEnd + 16 ≤ (stackPtr s).toNat →
    ∃ a, PageStores s a ∧ LocalPath consumeCode s a ∧
      if Page.network p then
        Pending s a (pcAt 0x49b8) p ∧
        ∀ b, ReadResult a b file →
          ∃ t, Consumed s t p file ∧ PageStores b t ∧ LocalPath consumeCode b t ∧
            ∀ v, Page.parse p file = some v →
              Resident t.external dstAddr (JobChannel.Network.Fixture.mac (Page.card p))
      else Consumed s a p file

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
