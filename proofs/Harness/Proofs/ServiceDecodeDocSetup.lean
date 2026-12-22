import Harness.Proofs.ServiceDecodeDocSpace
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

structure Params (s : X86.State σ) (raw : Bytes) : Prop where
  input : Input s raw
  constants : Constants s.external
  sentinel : Sentinel s.external

structure Flags (t : X86.State σ) (n : Nat) : Prop where
  rows : gpr t 10 = values
  base : gpr t 14 = rawBase
  model : gpr t 13 = modelBase
  out : gpr t 1 = batchBase
  len : gpr t 11 = BitVec.ofNat 64 n

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Flags.move (f : Flags t n)
    (h : ∀ r, r = 10 ∨ r = 14 ∨ r = 13 ∨ r = 1 ∨ r = 11 → gpr u r = gpr t r) :
    Flags u n :=
  ⟨(h 10 (by decide)).trans f.rows,(h 14 (by decide)).trans f.base,
   (h 13 (by decide)).trans f.model,(h 1 (by decide)).trans f.out,(h 11 (by decide)).trans f.len⟩

structure Core (s t : X86.State σ) (pc n j : Nat) (xs : Bytes) : Prop
    extends InReply s t pc 0 where
  regs : Flags t n
  cursor : Scan s t j xs
  lenRaw : j + xs.length = n

structure Fixed (s : X86.State σ) (m : σ) (n : Nat) : Prop where
  reset : Cleared m
  base : memLoad m (frameAt s 96) 64 = rawBase
  last : memLoad m (frameAt s 80) 64 = rawAt n

structure Begin (s t : X86.State σ) (n i j depth : Nat) (xs : Bytes) : Prop
    extends Core s t 0x319f n j xs where
  fixed : Fixed s t.external n
  row : memLoad t.external (frameAt s 48) 64 = BitVec.ofNat 64 i
  dep : memLoad t.external (frameAt s 72) 64 = BitVec.ofNat 64 depth
  more : depth < 64
  low : 0 < i
  high : i ≤ 65536

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem curEight (s : X86.State σ) : frameAt s 96 + 0x8 = frameAt s 88 := by
  rw [frameAt,frameAt,BitVec.add_assoc]; rfl

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem curEnd (s : X86.State σ) : frameAt s 96 + 0x10 = frameAt s 80 := by
  rw [frameAt,frameAt,BitVec.add_assoc]; rfl

theorem untouched (args : ReplyArgs s) (d : Changed m m' (SpanAt (frameAt s i) 8))
    (l : i ≤ 480) (r : k ≤ 480) (disj : i+8 ≤ k ∨ k+8 ≤ i) :
    memLoad m' (frameAt s k) 64 = memLoad m (frameAt s k) 64 := by
  have := args.localNat i l
  have := args.localNat k r
  have := args.room.2
  have := args.depth
  exact d.load _ _ (by omega) (by unfold SpanAt; intros; omega)

theorem keepCleared (h : Cleared m) (d : Changed m m' P)
    (off : ∀ k, 0x1008a7744 ≤ k → k < 0x1008a774c → ¬ P k) : Cleared m' := by
  have i : idCount.toNat = 0x1008a7744 := rfl
  have a : admittedAddr.toNat = 0x1008a7748 := rfl
  exact ⟨(d.load _ _ (by omega) (fun j lo hi => off j (by omega) (by omega))).trans h.id,
    (d.load _ _ (by omega) (fun j lo hi => off j (by omega) (by omega))).trans h.admitted⟩

variable [Separate σ]

theorem saveOne (p : InReply s t pc 0) (w : PutBlock t u j x y)
    (eq : x = frameAt s k) (fit : k ≤ 480) (size : 48 ≤ k) :
    Track s u t.external j (SpanAt (frameAt s k) 8) ∧
      memLoad u.external (frameAt s k) 64 = y :=
  (Track.init p _).save w eq fit size (fun _ h => h)

theorem wrSlot (p : InReply s t pc 0) (eq : x = frameAt s k) (fit : k ≤ 480)
    (size : 8 ≤ k) : DataWritable t x 8 :=
  (Track.init p (Moved s)).wr eq fit size

omit [Separate σ] in
theorem keepReset (args : ReplyArgs s) (h : Cleared m)
    (d : Changed m m' (SpanAt (frameAt s i) 8)) (l : i ≤ 480) : Cleared m' := by
  have := args.localNat i l
  have := args.depth
  exact keepCleared h d (by unfold SpanAt; intros; omega)

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
