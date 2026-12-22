import Harness.Proofs.Controller.ParseIdSetup
import Harness.Proofs.Controller.ParseFields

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

structure IdLocals (s : X86.State σ) (cnt calls seen n : Nat) : Prop where
  tally : memLoad s.external tallySlot 32 = word32 calls
  count : memLoad s.external countSlot 64 = word cnt
  length : memLoad s.external totalSlot 64 = word n
  used : memLoad s.external usedSlot 32 = word32 seen
  index : memLoad s.external indexSlot 64 = word seen

structure IdArgs (s : X86.State σ) (size cnt idx pos n : Nat) (tag : UInt8) : Prop where
  value : gpr s 0 = tag.toBitVec.setWidth 64
  row : gpr s 1 = word (16*idx)
  offset : gpr s 3 = word pos
  len : gpr s 6 = word n
  size : gpr s 7 = word size
  ptr : gpr s 9 = bump replyAddr pos
  index : gpr s 14 = word idx
  pending : idx < cnt → (gpr s 15).setWidth 8 = 0

def Quiet (s t : X86.State σ) : Prop := Keep s t [2,8,10,11,12,13]

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem Quiet.refl (s : X86.State σ) : Quiet s s := fun _ _ => rfl

theorem Quiet.same (h : Quiet s t) (e : gpr u = gpr t) : Quiet s u :=
  fun j free => by rw [e]; exact h j free

theorem Quiet.write (h : Quiet s t) {r : Reg} (e : gpr u = setReg (gpr t) r v)
    (ok : r ∈ ([2,8,10,11,12,13] : List Reg) := by decide) : Quiet s u := by
  intro j free
  have ne : j ≠ r := fun eq => free (eq.symm ▸ ok)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h j free

theorem Quiet.then (h : Quiet s t) (j : Quiet t u) : Quiet s u :=
  fun r free => (j r free).trans (h r free)

theorem IdArgs.keep (r : IdArgs s size cnt idx pos n tag) (q : Quiet s t) :
    IdArgs t size cnt idx pos n tag :=
  ⟨(q 0 (by decide)).trans r.value,(q 1 (by decide)).trans r.row,
    (q 3 (by decide)).trans r.offset,(q 6 (by decide)).trans r.len,
    (q 7 (by decide)).trans r.size,(q 9 (by decide)).trans r.ptr,
    (q 14 (by decide)).trans r.index,
    fun more => by rw [q 15 (by decide)]; exact r.pending more⟩

theorem IdLocals.same (l : IdLocals s cnt calls seen n) (same : t.external = s.external) :
    IdLocals t cnt calls seen n := by
  constructor <;> rw [same]
  · exact l.tally
  · exact l.count
  · exact l.length
  · exact l.used
  · exact l.index

theorem firstOctet (m : σ) (x : Word) (value : memLoad m x 64 = word n) (small : n < 256) :
    memLoad m x 8 = n.toUInt8.toBitVec := by
  apply memLoad_eq_of_memByte (by decide)
  intro i lt
  have zero : i = 0 := by omega
  subst i
  rw [← storedByte_memLoad m x (n := 64) 0 (by decide),value]
  simp only [storedByte,natWord (i := n) (by omega),Nat.mul_zero,Nat.shiftRight_zero]
  change UInt8.ofNat n = UInt8.ofNat n.toUInt8.toNat
  rw [encodeSize small]

end

theorem IdLocals.below (l : IdLocals s cnt calls seen n) (h : Binary.Change s t lo hi)
    (bound : hi ≤ indexSlot.toNat) : IdLocals t cnt calls seen n := by
  have w : Binary.Change s t lo indexSlot.toNat := h.expand (Nat.le_refl _) bound
  constructor
  · rw [readAbove w (by decide) (by decide),l.tally]
  · rw [readAbove w (by decide) (by decide),l.count]
  · rw [readAbove w (by decide) (by decide),l.length]
  · rw [readAbove w (by decide) (by decide),l.used]
  · rw [readAbove w (Nat.le_refl _) (by decide),l.index]

end Parsing

end JobChannel.Controller
