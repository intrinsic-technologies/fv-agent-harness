import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.ServiceObservableLibCompare

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open ToolsArgs (Returned LibLayout libSpill CStringAt)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ulib

def ProtectedStrcmp : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {xs ys : Bytes},
    Launch.Machine.srcEnd ≤ (pushAddr s).toNat →
    (stackTop s ≠ pcAt 0x49b8 ∧ stackTop s ≠ pcAt 0x1a82 ∧ stackTop s ≠ pcAt 0x18cc) →
    SafeReturn (stackTop s) → Binary.Site strcmpCode s 0xe0 → LibLayout strcmpCode s →
    (∀ t : X86.State σ, t.external = libSpill s →
      CStringAt t (gpr s 7) xs ∧ CStringAt t (gpr s 6) ys) →
    ∃ v r, Returned strcmpCode s v (libSpill s) ((r : BitVec 32).setWidth 64) ∧
      ProtectedWalk s v ∧ (r = 0 ↔ xs = ys)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
