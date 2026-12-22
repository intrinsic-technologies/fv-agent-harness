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

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ]

def Continues (s : X86.State σ) (raw : Bytes) (i : Nat) (again : Doc.Resume) : Prop :=
  ∀ {t j book fs xs}, Doc.Begin s t raw.length i j fs.length xs →
    Doc.Position raw j xs → Doc.Pending s raw t.external book i j fs →
    CertWalk s t → Completed s raw (again book i fs xs)

def BeginResult (s : X86.State σ) (raw : Bytes) (book : Doc.Archive) (i : Nat)
    (fs : List Doc.Parent) : Option (Bytes × Bytes) → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (key,tail) =>
    Doc.Position raw (raw.length-tail.length) tail ∧ ∃ u,
      Doc.Atom.Start s u raw.length i (raw.length-tail.length) fs.length tail ∧
      Doc.Waiting s raw u.external book i (raw.length-tail.length) key fs ∧ CertWalk s u

def DocumentBranch : Prop := HighEpilogue → HighDoc

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
