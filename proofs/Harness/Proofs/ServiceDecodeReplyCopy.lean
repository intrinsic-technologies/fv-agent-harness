import Harness.Proofs.ServiceDecodeReply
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

variable [Separate σ] {n nextSize : Nat} {y : Word}

def CopyChanges (s : X86.State σ) (x : Word) (n j : Nat) :=
  ((stackPtr s).toNat ≤ j+504 ∧ j+488 < (stackPtr s).toNat) ∨ SpanAt x n j

theorem InReply.pushRoom (p : InReply s t i n) : DataWritable t (pushAddr t) 8 := by
  have := p.args.bottomNat
  have := p.args.depth
  have := p.args.room.2
  have := congrArg BitVec.toNat p.sp
  have eq : (pushAddr t).toNat = (stackPtr t).toNat - 8 := sub_nat (by change 8 ≤ _; omega)
  exact p.loaded.write (.inr (.inl (by omega)))

omit [Separate σ] in
theorem InReply.extend (p : InReply s t i n) (le : n ≤ nextSize) (bound : nextSize ≤ 1048576) :
    InReply s t i nextSize :=
  { p with delta := p.delta.widen (by unfold ReplyLocal; intros; omega), size := bound }

end JobChannel.HTTPS.Agent.ServiceElf.Decode
