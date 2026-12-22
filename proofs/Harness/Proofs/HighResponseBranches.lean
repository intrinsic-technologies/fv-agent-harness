import Harness.Proofs.HighResponseSpec
import Harness.Proofs.HighResponseScope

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

def HighEpilogue : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {bs : Bytes},
    Decode.InReply s t 0x3fa9 bs.length → dword t 15 = BitVec.ofNat 32 bs.length →
    Resident t.external batchBase bs → SafeReturn (stackTop s) → CertWalk s t →
    ∃ u, ReplyDone s u bs ∧ u.external = t.external ∧ CertWalk s u

def HighValidate : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {raw : Bytes}, Binary.Site entryCode s 0x3040 →
    ReplyArgs s → Resident s.external rawBase raw → raw.length = (dword s 6).toNat →
    SafeReturn (stackTop s) →
    if fits 4194304 raw.length ∧ text raw = true then
      ∃ u, DocumentStart s u raw ∧ CertWalk s u
    else ∃ u, ReplyDone s u [] ∧ Cleared u.external ∧ CertWalk s u

def Completed (s : X86.State σ) (raw : Bytes) : Doc.Plan → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (book,limit) => ∃ u, Doc.Core s u 0x3784 raw.length raw.length [] ∧
      Cleared u.external ∧ Doc.Complete u.external raw book limit ∧
      Provider.document raw = some (book.tree 1) ∧ CertWalk s u

def HighDoc : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {raw : Bytes}, Doc.Params s raw → DocumentStart s t raw →
    SafeReturn (stackTop s) → CertWalk s t → Completed s raw (Doc.plan raw)

def Projected (s : X86.State σ) (tab : Table) (raw : Bytes) (chunks : List Bytes) : Prop :=
  match Projection.project tab (Controller.owner .primeCounting).model with
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (a,items) => ∃ u, Projection.Finish s u raw a (tab.row a).next chunks items ∧
      CertWalk s u

def HighProject : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {raw : Bytes} {tab : Table} {chunks : List Bytes},
    Projection.Start s t raw tab → Projection.Spans t.external tab raw chunks →
    SafeReturn (stackTop s) → CertWalk s t → Projected s tab raw chunks

def HighEmit : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {raw : Bytes} {a stop : Nat} {chunks : List Bytes} {items : List Item},
    Projection.Finish s t raw a stop chunks items → SafeReturn (stackTop s) → CertWalk s t →
    ∃ u, ReplyDone s u (serialize items) ∧ Retained u.external raw a stop chunks ∧ CertWalk s u

def RunResponse [zone : Transport.SiteScope] : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {raw : Bytes}, Binary.Site entryCode s 0x3040 →
    ReplyArgs s → Constants s.external → Sentinel s.external →
    Resident s.external rawBase raw → raw.length = (dword s 6).toNat →
    SafeReturn (stackTop s) →
    ∃ t, ReplyDone s t (fn raw).1 ∧ FunctionData t.external raw (fn raw) ∧
      CertWalk (zone := zone) s t

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
