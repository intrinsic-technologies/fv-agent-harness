import Harness.Proofs.HighResponseBranches

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport (CertWalk SafeReturn)

def HighMember : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {n i j parent : Nat} {xs : Bytes} {names : List Bytes},
    Doc.Member.Start s t n i j parent xs names →
    SafeReturn (stackTop s) → CertWalk s t →
    match Doc.Member.parse n names xs with
    | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | some (key,tail) => ∃ u, Doc.Member.Finish s t u n i j key tail ∧ CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
