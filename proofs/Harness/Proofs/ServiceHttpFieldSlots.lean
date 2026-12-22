import Harness.Proofs.ServiceHttpRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd Environment)

def flagWord (b : Bool) : BitVec 32 := if b then 1 else 0
def countedFlag : Option Mode → BitVec 32
  | some (.counted _) => 1
  | _ => 0
def chunkFlag : Option Mode → BitVec 32
  | some .chunked => 1
  | _ => 0
def payloadLength : Option Mode → Word
  | some (.counted n) => BitVec.ofNat 64 n
  | _ => 0
def ValidFields (h : Fields) := ∀ n, h.framing = some (.counted n) → 0 < n ∧ n ≤ bodyMax

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j k n lo hi : Nat} {h : Fields}
    {b c d e : BitVec 32} {v : Word}

structure FlagSlots (s : X86.State σ) (b c d e : BitVec 32) (v : Word) : Prop where
  output : slot64 s 88 = rawPtr
  length : slot64 s 64 = v
  identity : slot32 s 72 = b
  chunked : slot32 s 44 = c
  json : slot32 s 48 = d
  counted : slot32 s 52 = e

abbrev FieldSlots (s : X86.State σ) (h : Fields) :=
  FlagSlots s (flagWord h.identity) (chunkFlag h.framing) (flagWord h.json)
    (countedFlag h.framing) (payloadLength h.framing)

structure Pointers (s : X86.State σ) : Prop where
  first : gpr s 15 = pcAt 0x2742a
  second : gpr s 3 = pcAt 0x272f4

structure Pending (s : X86.State σ) (n : Nat) (h : Fields) : Prop where
  slots : FieldSlots s h
  index : slot32 s 68 = BitVec.ofNat 32 n
  ptr : Pointers s
  valid : ValidFields h

structure HeaderTop (s : X86.State σ) (n : Nat) (h : Fields) : Prop where
  slots : FieldSlots s h
  index : dword s 13 = BitVec.ofNat 32 n
  ptr : Pointers s
  valid : ValidFields h

omit [Bindings] [MemoryModel σ] trans event [DataModel σ] in
theorem lowSlot (s : X86.State σ) (off : Nat) :
    slot32 s off = (slot64 s off).setWidth 32 := by
  rw [slot32,slot64,BitVec.setWidth_eq_extractLsb' (by decide)]
  apply memLoad_eq_of_memByte (by decide)
  intro i lt
  have cut (v : Word) :
      (v.extractLsb' 0 32).extractLsb' (8*i) 8 = v.extractLsb' (8*i) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb']
    simp [hk,show 8*i+k < 32 by omega]
  rw [storedByte_extractLsb',cut,← storedByte_extractLsb',storedByte_memLoad _ _ i (by omega)]

theorem FlagSlots.move (a : FlagSlots s b c d e v) (q : FrameAt s i)
    (ch : Binary.Change s t lo hi) (cut : hi ≤ (stackPtr s).toNat)
    (bp : gpr t 5 = gpr s 5) : FlagSlots t b c d e v :=
  ⟨(q.slot ch cut bp 88).2.trans a.output,(q.slot ch cut bp 64).2.trans a.length,
    (q.slot ch cut bp 72).1.trans a.identity,(q.slot ch cut bp 44).1.trans a.chunked,
    (q.slot ch cut bp 48).1.trans a.json,(q.slot ch cut bp 52).1.trans a.counted⟩

theorem HeaderTop.move (a : HeaderTop s n h) (q : FrameAt s i)
    (ch : Binary.Change s t lo hi) (cut : hi ≤ (stackPtr s).toNat)
    (keep : Kept s t) : HeaderTop t n h :=
  ⟨a.slots.move q ch cut (keep 5 (by decide)),by rw [dword,keep 13 (by decide)]; exact a.index,
    ⟨(keep 15 (by decide)).trans a.ptr.first,(keep 3 (by decide)).trans a.ptr.second⟩,a.valid⟩

theorem Pending.move (a : Pending s n h) (q : FrameAt s i)
    (ch : Binary.Change s t lo hi) (cut : hi ≤ (stackPtr s).toNat)
    (bp : gpr t 5 = gpr s 5) (ptr : Pointers t) : Pending t n h :=
  ⟨a.slots.move q ch cut bp,(q.slot ch cut bp 68).1.trans a.index,ptr,a.valid⟩

omit [Bindings] [MemoryModel σ] trans event [DataModel σ] in
theorem Pointers.move (a : Pointers s) (keep : Kept s t) : Pointers t :=
  ⟨(keep 15 (by decide)).trans a.first,(keep 3 (by decide)).trans a.second⟩

theorem Pending.path (a : Pending s n h) (q : FrameAt s i) (p : Local s t j 0)
    (keep : Kept s t) : Pending t n h :=
  a.move q p.ch (Nat.le_refl _) p.bp (a.ptr.move keep)

omit [Bindings] [MemoryModel σ] trans event [DataModel σ] in
theorem HeaderTop.saved (a : HeaderTop s n h) (b : HeaderSaved s t) :
    FieldSlots t h ∧ slot32 t 68 = BitVec.ofNat 32 n :=
  ⟨⟨b.output.trans a.slots.output,b.length.trans a.slots.length,
    b.identity.trans a.slots.identity,b.chunked.trans a.slots.chunked,
    b.json.trans a.slots.json,b.counted.trans a.slots.counted⟩,b.index.trans a.index⟩

variable [Separate σ]

theorem Pending.putLength {z : BitVec 64}
    (q : FrameAt s i) (a : FlagSlots s b c d e v)
    (w : SlotPut s t j 64 z) :
    FlagSlots t b c d e z :=
  ⟨(w.other q 88 64).trans a.output,w.value,
    (w.other q 72 32).trans a.identity,(w.other q 44 32).trans a.chunked,
    (w.other q 48 32).trans a.json,(w.other q 52 32).trans a.counted⟩

theorem Pending.putIdentity {z : BitVec 32}
    (q : FrameAt s i) (a : FlagSlots s b c d e v)
    (w : SlotPut s t j 72 z) :
    FlagSlots t z c d e v :=
  ⟨(w.other q 88 64).trans a.output,(w.other q 64 64).trans a.length,
    w.value,(w.other q 44 32).trans a.chunked,
    (w.other q 48 32).trans a.json,(w.other q 52 32).trans a.counted⟩

theorem Pending.putChunked {z : BitVec 32}
    (q : FrameAt s i) (a : FlagSlots s b c d e v)
    (w : SlotPut s t j 44 z) :
    FlagSlots t b z d e v :=
  ⟨(w.other q 88 64).trans a.output,(w.other q 64 64).trans a.length,
    (w.other q 72 32).trans a.identity,w.value,
    (w.other q 48 32).trans a.json,(w.other q 52 32).trans a.counted⟩

theorem Pending.putJson {z : BitVec 32}
    (q : FrameAt s i) (a : FlagSlots s b c d e v)
    (w : SlotPut s t j 48 z) :
    FlagSlots t b c z e v :=
  ⟨(w.other q 88 64).trans a.output,(w.other q 64 64).trans a.length,
    (w.other q 72 32).trans a.identity,(w.other q 44 32).trans a.chunked,
    w.value,(w.other q 52 32).trans a.counted⟩

theorem Pending.putCounted {z : BitVec 32}
    (q : FrameAt s i) (a : FlagSlots s b c d e v)
    (w : SlotPut s t j 52 z) :
    FlagSlots t b c d z v :=
  ⟨(w.other q 88 64).trans a.output,(w.other q 64 64).trans a.length,
    (w.other q 72 32).trans a.identity,(w.other q 44 32).trans a.chunked,
    (w.other q 48 32).trans a.json,w.value⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
