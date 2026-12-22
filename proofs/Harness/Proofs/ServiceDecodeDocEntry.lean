import Harness.Proofs.ServiceDecodeDocSetup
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

variable {depth : Nat}

theorem Core.later (p : Core s t pc n j xs) (q : Cursor c t u k)
    (same : ∀ r, r = 5 ∨ r = 4 ∨ r = 3 ∨ r = 0 ∨ r = 9 ∨
      r = 10 ∨ r = 14 ∨ r = 13 ∨ r = 1 ∨ r = 11 → gpr u r = gpr t r) :
    Core s u k n j xs :=
  ⟨p.toInReply.later q (same 5 (by decide)) (same 4 (by decide)) (same 3 (by decide)),
   p.regs.move (fun _ h => same _ (.inr (.inr (.inr (.inr (.inr h)))))),
   p.cursor.move q.mem (same 0 (by decide)) (same 9 (by decide)),p.lenRaw⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Flags.skip (r : Flags t n) (stable : Stable t u 2 6) : Flags u n := by
  apply r.move
  intro i h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> exact stable _ (by decide) (by decide) (by decide)

theorem Skipped.core (q : Skipped s t u pc j xs 2 6) (r : Flags t n)
    (len : j + xs.length = n) : Core s u pc n (skip j xs) (ws xs) :=
  ⟨q.toInReply,r.skip q.stable,q.cursor,skip_len.trans len⟩

variable [Separate σ] [StackModel σ]

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
