import Harness.Proofs.ProcessHighDeliverSpec
import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport (ProtectedWalk SafeReturn)

def ProtectedQuoted : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {p : Word} {xs raw : Bytes},
    Binary.Site Quote.code s 0x2f5a → ParserArgs s p xs →
    (gpr s 6).toNat + raw.length ≤ 0x1008a7744 →
    Buffer s.external (gpr s 6) raw → dword s 2 = Controller.word32 raw.length →
    SafeReturn (stackTop s) →
    (stackTop s ≠ pcAt 0x49b8 ∧ stackTop s ≠ pcAt 0x1a82 ∧ stackTop s ≠ pcAt 0x18cc) →
    ∃ t, Parsed s t (p.toNat + xs.length) (eat xs (quoted raw)) ∧ ProtectedWalk s t

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedDeliver : Prop :=
  ∀ {s : Slot.CPU} {book : History.State} {raw : Bytes},
    Binary.Site Delivery.code s 0x2bc7 → Entry .receive s book raw →
    Decode.Loaded s.external → Decode.Sentinel s.external → stackTop s = pcAt 0x4aff →
    ∃ t, Body .receive s t (History.reply Decode.fn book raw) ∧ ProtectedWalk s t

def ProtectedFinished : Prop :=
  ∀ {s : Slot.CPU}, Binary.Site finishedCode s 0x2f48 → ToolsArgs.LibLayout finishedCode s →
    statePtr.toNat + 4 ≤ (pushAddr s).toNat → DataReadable s statePtr 4 →
    ∀ history : History.State, memLoad s.external statePtr 32 = history.mode.word →
    stackTop s = pcAt 0x4ba2 → Launch.Machine.srcEnd ≤ (pushAddr s).toNat →
    ∃ t, ToolsArgs.Returned finishedCode s t (ToolsArgs.libSpill s)
        (if finished history then 1 else 0) ∧ ProtectedWalk s t

theorem ProtectedDeliver.highDeliver (h : ProtectedDeliver) : HighDeliver := by
  intro s book raw site args loaded zero target
  obtain ⟨u,body,path⟩ := h site args loaded zero target
  exact ⟨u,body,path.walk⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
