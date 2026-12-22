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

def ItemResult (s : X86.State σ) (m : σ) (tab : Table) :
    Option (List Bytes × List Item) → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (next,out) => ∃ u, Projection.At s u 0x3e3e tab next out ∧
      Changed m u.external (Projection.Writes s) ∧ CertWalk s u

def HighItem : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {tab : Table} {seen : List Bytes} {items : List Item} {i : Nat},
    Projection.At s t 0x39b3 tab seen items → field32 t.external (frameAt s 48) i →
    0 < i → i < tab.limit → SafeReturn (stackTop s) → CertWalk s t →
    ItemResult s t.external tab (Projection.item tab i seen items)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
