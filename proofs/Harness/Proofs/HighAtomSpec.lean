import Harness.Proofs.HighResponseBranches

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools
open Transport (CertWalk SafeReturn)

def HighStoreKind : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ]
    {s t : X86.State σ} {n i j kind : Nat} {xs : Bytes},
    Constants s.external → Doc.Atom.Arrived s t n i j kind xs →
    0 < i → i ≤ 65536 → CertWalk s t →
    ∃ u, Doc.Atom.Tagged s t u n i kind (ws xs) ∧ CertWalk s u

def HighGate : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ]
    {s t u : X86.State σ} {n i kind : Nat} {xs : Bytes},
    Doc.Atom.Tagged s t u n i kind xs → kind < 32 → CertWalk s u →
    ∃ v, Doc.Atom.AtGate s v (if kind ≤ 2 then 0x3633 else 0x365c) n i (n-xs.length) xs ∧
      v.external = u.external ∧ dword v 7 = BitVec.ofNat 32 kind ∧ CertWalk s v

def HighAtom : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {n i j d : Nat} {xs : Bytes},
    Constants s.external → Doc.Atom.Start s t n i j d xs → text xs = true →
    SafeReturn (stackTop s) → CertWalk s t →
    match Doc.Atom.parse n xs with
    | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | some o => ∃ u, Doc.Atom.Finish s t u n i j d o ∧ CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
