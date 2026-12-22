import Harness.Proofs.ServiceDecodeMemberSpace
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

namespace Doc.Member

theorem Slots.move (q : Slots s m n) (args : ReplyArgs s) (ch : Changed m m' (Moved s)) :
    Slots s m' n := by
  have := args.localNat 88 (by decide)
  have := args.room.2
  have := args.depth
  have := args.localNat 56 (by decide)
  have := args.localNat 120 (by decide)
  have := args.localNat 104 (by decide)
  have := args.localNat 112 (by decide)
  exact ⟨(ch.load _ _ (by omega) (by unfold Moved pos SpanAt; intros; omega)).trans q.model,
    (ch.load _ _ (by omega) (by unfold Moved pos SpanAt; intros; omega)).trans q.out,
    (ch.load _ _ (by omega) (by unfold Moved pos SpanAt; intros; omega)).trans q.count,
    (ch.load _ _ (by omega) (by unfold Moved pos SpanAt; intros; omega)).trans q.base⟩

variable [Separate σ]

variable [StackModel σ]

end Doc.Member
end JobChannel.HTTPS.Agent.ServiceElf.Decode
