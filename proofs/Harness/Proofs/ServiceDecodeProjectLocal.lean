import Harness.Proofs.ServiceDecodeProjectRemember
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

variable [Separate σ]

theorem InReply.localWrite (p : InReply s t pc 0) (k : Nat) (le : k ≤ 480) (sz : n ≤ k) :
    DataWritable t (gpr t 5 + (-BitVec.ofNat 64 k)) n := by
  rw [p.bp]
  have := p.args.localNat k le
  have := p.args.depth
  have := p.args.room.2
  exact p.loaded.write (.inr (.inl (by change 0x103ef1000 ≤ (frameAt s k).toNat ∧
    (frameAt s k).toNat + n ≤ 0x103ff0000; omega)))

theorem InReply.localPut {val : BitVec n} (p : InReply s t pc 0) (k : Nat)
    (w : PutBlock t u j x val) (loc : x = frameAt s k) (lo : 40+n/8 ≤ k) (hi : k ≤ 480)
    (size : n ≤ 64) (whole : n%8 = 0) :
    InReply s u j 0 ∧ Changed t.external u.external (SpanAt (frameAt s k) (n/8)) ∧
      memLoad u.external (frameAt s k) n = val := by
  rw [loc] at w
  have := p.args.localNat k hi
  have := p.args.depth
  have := p.args.room.2
  refine ⟨p.put w (by omega) (by unfold SpanAt ReplyLocal; intros; omega),?_,?_⟩
  · rw [w.mem]; exact change _ _ _ (by omega)
  · rw [w.mem]; exact p.loaded.self (s := t) _ _ (.inr (.inl (by omega))) whole (by omega)

namespace Projection
def Reject (s : X86.State σ) := ∃ u, ReplyDone s u []

theorem reject [StackModel σ] (p : InReply s t 0x3fa9 0) (zero : dword t 15 = 0) : Reject s := by
  obtain ⟨u,h,_⟩ := InReply.done (bs := []) p zero (by intro i hi; cases hi)
  exact ⟨u,h⟩

end Projection

end JobChannel.HTTPS.Agent.ServiceElf.Decode
