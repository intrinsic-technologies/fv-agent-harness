import Harness.Proofs.ServiceDecodeDocWord
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

namespace Atom

structure Lit (s t : X86.State σ) (pc n i j : Nat) (b : UInt8) (xs : Bytes) : Prop
    extends Core s t pc n j xs where
  index : gpr t 15 = rowIndex i
  first : octet t 6 = b.toBitVec

theorem Lit.step (p : Lit s t pc n i j b xs) (q : Cursor c t u k)
    (same : ∀ r, r ≠ 2 → r ≠ 7 → r ≠ 8 → gpr u r = gpr t r) :
    Lit s u k n i j b xs :=
  ⟨p.toCore.later q (by intro r h; rcases h with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact same _ (by decide) (by decide) (by decide)),
    (same 15 (by decide) (by decide) (by decide)).trans p.index,
    by rw [octet,same 6 (by decide) (by decide) (by decide)]; exact p.first⟩

variable [Separate σ] [StackModel σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
