import Harness.Proofs.HighPageSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Launch.Machine (consumeCode)

def Guarded : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ},
    LocalPath consumeCode s t → CertWalk s t → (t.RIP = pcAt 0x49b8 ∨ t.RIP = pcAt 0x198d) →
    ∀ zone : SiteScope, (∀ i, i ≠ 0x49b8 → @SiteScope.allowed zone i) →
      (letI := zone; CertWalk s t)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
