import Harness.Proofs.HighResponseBranches
import Harness.Proofs.ServiceDecodeNumeric

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
open Transport (CertWalk SafeReturn)

def HighNumber : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {b : UInt8} {xs : Bytes} {n i j d : Nat},
    Constants s.external →
    Doc.Atom.Branch s t (if (b::xs).head? = some 45 then 0x348b else 0x3494) n i j d b xs →
    SafeReturn (stackTop s) → CertWalk s t →
    match Number.scan (b::xs) with
    | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | some (kind,len) =>
      let rest := ws ((b::xs).drop len)
      ∃ u, Doc.Atom.AtGate s u 0x365c n i (n-rest.length) rest ∧
        field32 u.external (cell i 0) kind ∧ Changed t.external u.external (Number.Writes s i) ∧
        CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
