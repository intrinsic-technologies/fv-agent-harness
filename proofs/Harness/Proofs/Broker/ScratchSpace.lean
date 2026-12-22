import Harness.Proofs.Broker.InitRoom

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {key nonce binding hdr body ad bytes : Bytes}
  {l ptr : Word} {len : Nat} {start : X86.State σ}

theorem Lower.reserve (h : Lower s x (n+i)) :
    ∃ y, Lower s y n ∧ y.toNat + 8*i = x.toNat := by
  induction i generalizing x with
  | zero => exact ⟨x,h,rfl⟩
  | succ i ih =>
    have enough : floor+8 ≤ x.toNat := h.1
    obtain ⟨y,room,dist⟩ := ih (x := x-8) h.2.2.2
    rw [BitVec.toNat_sub_of_le (show (8 : Word) ≤ x from
      (by change 8 ≤ x.toNat; omega)),show (8 : Word).toNat = 8 by rfl] at dist
    exact ⟨y,room,by omega⟩

theorem Lower.allocate (h : Lower s x 18) :
    Lower s (x-128) 2 ∧ (x-128).toNat + 128 = x.toNat := by
  obtain ⟨y,room,dist⟩ := h.reserve (n := 2) (i := 16)
  have num : (x-128).toNat = y.toNat := by
    rw [BitVec.toNat_sub_of_le (show (128 : Word) ≤ x from
      (by change 128 ≤ x.toNat; omega)), show (128 : Word).toNat = 128 by rfl]
    omega
  rw [BitVec.toNat_inj.mp num]
  exact ⟨room,dist⟩

def localsAt (s : X86.State σ) := stackPtr s - 152

structure ScratchSpace (s : X86.State σ) (l : Word) : Prop where
  stack : floor ≤ l.toNat
  bytes : WritableRange s l 128
  read : ∀ i, i < 128 → DataReadable s (bump l i) 1
  count : DataWritable s l 8
  inspect : DataReadable s l 8
  first : DataWritable s (bump l 16) 8
  last : DataWritable s (bump l 24) 4
  counter : DataWritable s (bump l 80) 8

theorem ScratchSpace.move (r : ScratchSpace s l) (ch : Change s t lo hi) : ScratchSpace t l :=
  ⟨r.stack,r.bytes.move ch,fun i lt => ch.read (r.read i lt),ch.write r.count,ch.read r.inspect,
    ch.write r.first,ch.write r.last,ch.write r.counter⟩

theorem ScratchSpace.off (r : ScratchSpace s l) (lt : i < 128 := by decide) :
    (bump l i).toNat = l.toNat+i := r.bytes.address lt

theorem ScratchSpace.room (r : ScratchSpace s l) (bound : i+j ≤ 128 := by decide)
    (ok : i < 128 := by decide) : WritableRange s (bump l i) j :=
  r.bytes.slice bound (by have := r.bytes.bound; omega)

theorem ScratchSpace.context (r : ScratchSpace s l) : InitRoom s (bump l 80) :=
  ⟨r.room,r.counter⟩

theorem ScratchSpace.source (r : ScratchSpace s l) (live : Resident s.external (bump l i) raw)
    (fit : i+raw.length ≤ 128) : ByteSource s (bump l i) raw := by
  refine ⟨?_,live⟩
  intro j lt
  rw [← bump_add]
  exact r.read _ (by omega)

end Binary

end JobChannel.Broker.Linked
