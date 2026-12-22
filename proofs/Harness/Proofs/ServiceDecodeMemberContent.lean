import Harness.Proofs.ServiceDecodeMemberSave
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

variable {names : List Bytes} {name key : Bytes} {parent idx fuel : Nat}

theorem Slots.keep (p : Slots s m n) (args : ReplyArgs s)
    (d : Changed m m' P) (off : ∀ l, Saves s l → ¬ P l) : Slots s m' n := by
  have := args.localNat 56 (by decide)
  have := args.localNat 104 (by decide)
  have := args.localNat 112 (by decide)
  have := args.localNat 120 (by decide)
  have := args.depth
  have := args.room.2
  constructor
  · exact (d.load _ _ (by omega) (fun l _ _ => off l (by unfold Saves SpanAt; omega))).trans p.model
  · exact (d.load _ _ (by omega) (fun l _ _ => off l (by unfold Saves SpanAt; omega))).trans p.out
  · exact (d.load _ _ (by omega) (fun l _ _ => off l (by unfold Saves SpanAt; omega))).trans p.count
  · exact (d.load _ _ (by omega) (fun l _ _ => off l (by unfold Saves SpanAt; omega))).trans p.base

structure Content (s : X86.State σ) (m : σ) (n i j k : Nat) (key tail : Bytes) : Prop where
  low : j+1+key.length < k
  bound : n ≤ 4194304
  len : k + tail.length = n
  slots : Slots s m n
  row : memLoad m (frameAt s 48) 64 = BitVec.ofNat 64 i
  ptr : memLoad m (pos s) 64 = rawAt k
  last : memLoad m (frameAt s 80) 64 = rawAt n
  word : CText m (tokenAt j) key
  src : Resident m (rawAt k) tail

def During (s : X86.State σ) (l : Nat) :=
  Spill s l ∨ SpanAt (frameAt s 64) 8 l ∨ (0x1008a7750 ≤ l ∧ l < 0x1009e7770)

theorem Content.keep (p : Content s m n i j k key tail) (args : ReplyArgs s)
    (d : Changed m m' (During s)) : Content s m' n i j k key tail := by
  have := args.depth
  have := args.room.2
  have := args.localNat 48 (by decide)
  have := args.localNat 56 (by decide)
  have := args.localNat 64 (by decide)
  have := args.localNat 80 (by decide)
  have := args.localNat 88 (by decide)
  have := args.localNat 120 (by decide)
  have := p.low
  have := p.bound
  have := p.len
  have := tokenAt_nat (i := j) (by omega)
  have := rawAt_nat (i := k) (by omega)
  refine ⟨p.low,p.bound,p.len,p.slots.keep args d ?_,?_,?_,?_,?_,?_⟩
  · unfold Saves During SpanAt Spill; intros; omega
  · rw [d.load _ _ (by omega) (by unfold During Spill SpanAt; intros; omega),p.row]
  · rw [d.load _ _ (by unfold pos; omega) (by unfold pos During Spill SpanAt; intros; omega),p.ptr]
  · rw [d.load _ _ (by omega) (by unfold During Spill SpanAt; intros; omega),p.last]
  · refine ⟨p.word.lo,p.word.hi,p.word.clean,d.bytes p.word.bytes ?_ ?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · unfold During SpanAt Spill; simp only [List.length_append,List.length_cons,List.length_nil]
      intros; omega
  · exact d.bytes p.src (by omega) (by unfold During Spill SpanAt; intros; omega)

theorem stableRow (p : Start s t n i j parent xs names)
    (d : Changed t.external m (Setup s j)) :
    memLoad m (frameAt s 48) 64 = BitVec.ofNat 64 i ∧
    memLoad m (frameAt s 80) 64 = rawAt n := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 48 (by decide)
  have := p.args.localNat 80 (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.localNat 224 (by decide)
  have := p.args.localNat 120 (by decide)
  have := p.args.localNat 64 (by decide)
  constructor
  · rw [d.load _ _ (by omega) (by unfold Setup Spill Moved pos SpanAt; intros; omega),p.row]
  · rw [d.load _ _ (by omega) (by unfold Setup Spill Moved pos SpanAt; intros; omega),p.fixed.last]

end Doc.Member
end JobChannel.HTTPS.Agent.ServiceElf.Decode
