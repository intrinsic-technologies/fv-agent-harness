import Harness.Proofs.ServiceDecodeDocExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a n d pc next kind : Nat} {x : Word}
  {xs ys : Bytes} {b : UInt8} {P Q : Nat → Prop} {c : Region}

structure Counters (s : X86.State σ) (m : σ) (n i : Nat) : Prop where
  fixed : Fixed s m n
  row : memLoad m (frameAt s 48) 64 = BitVec.ofNat 64 i
  next : memLoad m (frameAt s 64) 64 = BitVec.ofNat 64 (i+1)
  low : 0 < i
  high : i ≤ 65536

theorem Base.counters (p : Base s t pc n i j d xs) : Counters s t.external n i :=
  ⟨p.fixed,p.row,p.next,p.low,p.high⟩

def Range (s : X86.State σ) (k : Nat) :=
  (0x1008a7764 ≤ k ∧ k < 0x100de79a4) ∨
  ((stackPtr s).toNat ≤ k + 488 ∧ k + 232 < (stackPtr s).toNat) ∨
  SpanAt (frameAt s 72) 8 k ∨ Moved s k

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem movedRange (s : X86.State σ) : ∀ k, Moved s k → Range s k :=
  fun _ h => .inr (.inr (.inr h))

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem fieldRange (lo : 0 < a) (hi : a ≤ 65536) (slot : k ≤ 16)
    (s : X86.State σ) : ∀ l, SpanAt (cell a k) 4 l → Range s l := by
  intro l hit
  left
  have := cell_nat hi slot
  unfold SpanAt at hit
  omega

theorem nestRange (args : ReplyArgs s) (le : d < 64) :
    ∀ k, SpanAt (nest s d) 4 k → Range s k := by
  intro k hit
  right; left
  have := args.depth
  have := nestNat args le
  unfold SpanAt at hit
  omega

theorem Counters.move (p : Counters s m n i) (args : ReplyArgs s) (ch : Changed m m' P)
    (off : ∀ k, P k → Range s k) : Counters s m' n i := by
  have := args.depth
  have := args.room.2
  have := args.localNat 72 (by decide)
  have := args.localNat 88 (by decide)
  have delta := ch.widen off
  have slot : ∀ k, k = 48 ∨ k = 64 ∨ k = 80 ∨ k = 96 →
      memLoad m' (frameAt s k) 64 = memLoad m (frameAt s k) 64 := by
    intro k member
    have := args.localNat k (by omega)
    exact delta.load _ _ (by omega) (by unfold Range Moved pos SpanAt; intros; omega)
  exact ⟨⟨keepCleared p.fixed.reset delta (by unfold Range Moved pos SpanAt; intros; omega),
    (slot 96 (by decide)).trans p.fixed.base,(slot 80 (by decide)).trans p.fixed.last⟩,
    (slot 48 (by decide)).trans p.row,(slot 64 (by decide)).trans p.next,p.low,p.high⟩

theorem Counters.atDepth (p : Counters s t.external n i) (q : Core s t pc n j xs)
    (dep : gpr t 8 = BitVec.ofNat 64 d) (more : d < 64) : Base s t pc n i j d xs :=
  ⟨q,p.fixed,p.row,p.next,dep,p.low,p.high,more⟩

theorem preserveCursor (p : Core s t pc n j xs) (q : InReply s u next 0)
    (ch : Changed t.external u.external P) (keep : gpr u = gpr t)
    (off : ∀ k, P k → Range s k) (avoid : ∀ k, P k → ¬ Moved s k) :
    Core s u next n j xs := by
  have bound := p.cursor.fit
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 72 (by decide)
  have := p.args.localNat 88 (by decide)
  have := rawAt_nat (i := j) (by omega)
  refine ⟨q,p.regs.move (by intro r _; rw [keep]),⟨bound,?_,by rw [keep,p.cursor.here],
    by rw [keep,p.cursor.last],?_⟩,p.lenRaw⟩
  · exact (ch.widen off).bytes p.cursor.src (by omega)
      (by unfold Range Moved pos SpanAt; intros; omega)
  · unfold pos
    rw [ch.load (frameAt s 88) 64 (by omega) (fun l lo hi h => avoid l h ⟨lo,hi⟩)]
    exact p.cursor.ptr

theorem afterStore {r : Nat} {value : BitVec 32} (p : Core s t pc n j xs)
    (w : PutBlock t u next x value) (eq : x = cell a r) (lo : 0 < a) (hi : a ≤ 65536)
    (slot : r ≤ 16) [Separate σ] :
    Core s u next n j xs ∧ Changed t.external u.external (SpanAt (cell a r) 4) ∧
      memLoad u.external (cell a r) 32 = value := by
  have := p.args.depth
  have := p.args.localNat 88 (by decide)
  have := cell_nat hi slot
  obtain ⟨pu,res⟩ := (Track.init p.toInReply (SpanAt (cell a r) 4)).setField w eq lo hi slot
    (fun _ h => h)
  exact ⟨preserveCursor p pu.toInReply pu.diff w.regs (fieldRange lo hi slot s)
    (by unfold Moved pos SpanAt; intros; omega),pu.diff,res⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
