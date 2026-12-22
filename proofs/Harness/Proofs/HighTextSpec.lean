import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceHistoryText
import Harness.Proofs.ServiceHistoryStringField

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Controller (word32)
open ServiceElf.Transport (SafeReturn CertStep CertWalk)

structure HighText : Prop where
  text : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {bs : Bytes},
    Binary.Site Text.code s 0x2960 → ToolsArgs.LibLayout Text.code s →
    DataReadable s (stackPtr s) 8 → Text.Scan s bs →
    (gpr s 7).toNat + bs.length ≤ (pushAddr s).toNat → SafeReturn (stackTop s) →
    ∃ t, ToolsArgs.Returned Text.code s t (Text.after s bs)
      (if Harness.text bs then 1 else 0) ∧ CertWalk s t
  eat : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {p : Word} {xs pat : Bytes},
    Binary.Site Eat.code s 0x2a1a → Eat.Args s p xs pat → SafeReturn (stackTop s) →
    ∃ t, Eat.Done s t p xs pat (History.eat xs pat) ∧ CertWalk s t
  literal : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {c : Region} {s t : X86.State σ} {pc j n : Nat} {p : Word} {xs pat : Bytes},
    Active c s t pc → c.found image → (pcAt j).toNat < memoryLimit σ →
    (DataWritable t (pushAddr t) 8 → ∃ a, Pushed t a 0x2a1a (pcAt j) ∧ CertStep t a) →
    View t.external (gpr s 7) p xs → gpr t 7 = gpr s 7 →
    RoSlice n pat → gpr t 6 = pcAt n → dword t 2 = word32 pat.length → SafeReturn (pcAt j) →
    ∃ u, Matched c s t u j p xs pat (History.eat xs pat) ∧ CertWalk t u
  string_field : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {p : Word} {xs : Bytes} {n : Nat} {allow : Bool},
    Binary.Site Field.code s 0x2a5b → ParserArgs s p xs →
    dword s 6 = word32 n → n + 1 < 2^32 → (dword s 2 ≠ 0 ↔ allow = true) →
    SafeReturn (stackTop s) →
    ∃ t, Parsed s t (p.toNat + xs.length) ((field n allow xs).map Prod.snd) ∧ CertWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
