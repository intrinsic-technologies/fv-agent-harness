import Harness.Proofs.HighTextSpec
import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Controller (word32)
open ServiceElf.Transport (SafeReturn ProtectedWalk)

structure ProtectedText : Prop where
  text : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {bs : Bytes},
    Binary.Site Text.code s 0x2960 → ToolsArgs.LibLayout Text.code s →
    DataReadable s (stackPtr s) 8 → Text.Scan s bs →
    (gpr s 7).toNat + bs.length ≤ (pushAddr s).toNat → SafeReturn (stackTop s) →
    Space s 8 →
    (stackTop s ≠ pcAt 0x49b8 ∧ stackTop s ≠ pcAt 0x1a82 ∧ stackTop s ≠ pcAt 0x18cc) →
    ∃ t, ToolsArgs.Returned Text.code s t (Text.after s bs)
      (if Harness.text bs then 1 else 0) ∧ ProtectedWalk s t
  eat : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {p : Word} {xs pat : Bytes},
    Binary.Site Eat.code s 0x2a1a → Eat.Args s p xs pat → SafeReturn (stackTop s) →
    (stackTop s ≠ pcAt 0x49b8 ∧ stackTop s ≠ pcAt 0x1a82 ∧ stackTop s ≠ pcAt 0x18cc) →
    ∃ t, Eat.Done s t p xs pat (History.eat xs pat) ∧ ProtectedWalk s t
  string_field : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {p : Word} {xs : Bytes} {n : Nat} {allow : Bool},
    Binary.Site Field.code s 0x2a5b → ParserArgs s p xs →
    dword s 6 = word32 n → n + 1 < 2^32 → (dword s 2 ≠ 0 ↔ allow = true) →
    SafeReturn (stackTop s) →
    (stackTop s ≠ pcAt 0x49b8 ∧ stackTop s ≠ pcAt 0x1a82 ∧ stackTop s ≠ pcAt 0x18cc) →
    ∃ t, Parsed s t (p.toNat + xs.length) ((field n allow xs).map Prod.snd) ∧ ProtectedWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
