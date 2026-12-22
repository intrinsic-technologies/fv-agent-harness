import Harness.Proofs.HighDocSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport (CertWalk SafeReturn)

def HighClose : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t u : X86.State σ} {raw xs key : Bytes} {book : Doc.Archive}
    {i j : Nat} {fs : List Doc.Parent} {again : Doc.Resume} {o : Doc.Atom.Output},
    Doc.Params s raw → Continues s raw (i+1) again → Doc.Position raw j xs →
    Doc.Atom.Finish s t u raw.length i j fs.length o → Doc.Atom.Sound xs o →
    Doc.Waiting s raw t.external book i j key fs →
    SafeReturn (stackTop s) → CertWalk s u →
    Completed s raw (Doc.install again book i raw.length j fs key o)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
