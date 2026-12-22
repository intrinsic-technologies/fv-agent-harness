import Harness.Proofs.HighAtomSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport (SafeReturn CertWalk)

def HighQuoteCall : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t u : X86.State σ} {pc ret j n : Nat} {x : Word} {xs : Bytes},
    Decode.InReply s t pc 0 → Invoke t u 0x40a2 ret →
    gpr t 7 = frameAt s 96 → gpr t 6 = x → Doc.QuoteArea s x →
    memLoad t.external (frameAt s 96) 64 = rawBase →
    memLoad t.external (Doc.pos s) 64 = rawAt j →
    memLoad t.external (frameAt s 80) 64 = rawAt n →
    Resident t.external (rawAt j) xs → j+xs.length = n →
    n ≤ 4194304 → text xs = true → SafeReturn (pcAt ret) → CertWalk s u →
    ∃ v k, Doc.Quoted s t v x ret n j k xs ∧ CertWalk s v

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
