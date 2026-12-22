import Harness.Proofs.Controller.ParseLayout

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

structure Loop (s : X86.State σ) (size cnt idx pos calls seen : Nat) : Prop where
  total : gpr s 7 = word size
  count : gpr s 9 = word cnt
  index : gpr s 14 = word idx
  items : gpr s 10 = itemsAddr
  reply : gpr s 11 = replyAddr
  offset : gpr s 3 = word pos
  tally : gpr s 6 = word calls
  used : gpr s 12 = word seen
  pending : idx < cnt → (gpr s 15).setWidth 8 = 0

structure InBounds (size cnt idx pos calls seen : Nat) : Prop where
  fit : size ≤ replyMax
  items : cnt ≤ 8
  more : idx < cnt
  space : pos < size
  tally : calls ≤ idx
  used : seen ≤ 4096

structure TagAt (s : X86.State σ) (size cnt idx pos calls seen : Nat) (tag : UInt8) : Prop
    extends Loop s size cnt idx pos calls seen where
  value : gpr s 0 = tag.toBitVec.setWidth 64
  row : gpr s 1 = word (16*idx)
  next : gpr s 2 = word (pos+1)

structure LengthAt (s : X86.State σ) (size cnt idx pos calls seen : Nat) (tag : UInt8) : Prop
    extends Loop s size cnt idx pos calls seen where
  value : gpr s 0 = tag.toBitVec.setWidth 64
  row : gpr s 1 = word (16*idx)

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem Loop.preserved (l : Loop s size cnt idx pos calls seen)
    (h : ∀ j ∈ ([7,9,14,10,11,3,6,12,15] : List Reg), gpr t j = gpr s j) :
    Loop t size cnt idx pos calls seen :=
  ⟨(h 7 (by decide)).trans l.total,(h 9 (by decide)).trans l.count,
    (h 14 (by decide)).trans l.index,(h 10 (by decide)).trans l.items,
    (h 11 (by decide)).trans l.reply,(h 3 (by decide)).trans l.offset,
    (h 6 (by decide)).trans l.tally,(h 12 (by decide)).trans l.used,
    fun more => by rw [h 15 (by decide)]; exact l.pending more⟩

theorem Loop.same (l : Loop s size cnt idx pos calls seen) (e : gpr t = gpr s) :
    Loop t size cnt idx pos calls seen := l.preserved (fun _ _ => by rw [e])

theorem TagAt.same (h : TagAt s size cnt idx pos calls seen tag) (e : gpr t = gpr s) :
    TagAt t size cnt idx pos calls seen tag :=
  ⟨h.toLoop.same e,by rw [e,h.value],by rw [e,h.row],by rw [e,h.next]⟩

theorem LengthAt.same (h : LengthAt s size cnt idx pos calls seen tag) (e : gpr t = gpr s) :
    LengthAt t size cnt idx pos calls seen tag :=
  ⟨h.toLoop.same e,by rw [e,h.value],by rw [e,h.row]⟩

theorem InBounds.limit (r : InBounds size cnt idx pos calls seen) : idx < 8 :=
  Nat.lt_of_lt_of_le r.more r.items

theorem InBounds.small (r : InBounds size cnt idx pos calls seen) : pos < 2^32 :=
  Nat.lt_trans r.space (sizeLimit r.fit)

theorem InBounds.inc (r : InBounds size cnt idx pos calls seen) : pos+1 < 2^32 :=
  Nat.lt_of_le_of_lt r.space (sizeLimit r.fit)

theorem subword {r : Reg} (e : gpr s r = word n) (lt : n < 2^32) :
    dword s r = word32 n := by rw [dword,e,shrink32 lt]

theorem fullword {r : Reg} (e : gpr s r = word n) (lt : n < 2^32) :
    (dword s r).setWidth 64 = word n := by rw [subword e lt,widen32 lt]

theorem shift (i : Nat) : word i <<< 4 = word (16*i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem indexed (pos : Nat) : word pos + (replyAddr <<< 0) + 0 = bump replyAddr pos := by
  rw [BitVec.shiftLeft_zero,plus_zero,BitVec.add_comm]; rfl

theorem ne32 (l : i < j) (h : j < 2^32) : (word32 i == word32 j) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [natWord32 (by omega),natWord32 h] at same
  omega

end

end Parsing

end JobChannel.Controller
