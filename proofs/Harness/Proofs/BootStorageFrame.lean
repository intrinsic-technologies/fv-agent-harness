import Harness.Proofs.BootInvariants

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Ramfs
open X86 X86.Machine X86Proofs Harness.Proofs.KernelSupport.KernelRamModel
open Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Channel
open RamfsMut (sameArea)

variable {m n : Ram} {i : Slot} {j b : Nat}

def AllocationByte (x : Word) : Prop :=
  (0x20d008 ≤ x.toNat ∧ x.toNat < 0x20d010) ∨
  (0x4292e8 ≤ x.toNat ∧ x.toNat < 0x629300) ∨
  ∃ i : Slot, ((inodeAt i).toNat ≤ x.toNat ∧ x.toNat < (inodeAt i).toNat + 32) ∨
    ((inodeAt i).toNat + 104 ≤ x.toNat ∧ x.toNat < (inodeAt i).toNat + 8296)

theorem AllocationByte.low {x : Word} (h : AllocationByte x) : x.toNat < 0x1600000 := by
  rcases h with h|h|⟨i,h⟩
  · omega
  · omega
  have := inodeAt_val i
  have := i.isLt
  omega

def AllocFrame (m n : Ram) : Prop := ∀ x : Word, AllocationByte x → n[x]? = m[x]?

namespace AllocFrame
theorem header (s : AllocFrame m n) (i : Slot) :
    sameArea m n (inodeAt i).toNat ((inodeAt i).toNat + 32) :=
  fun x lo hi => s x (.inr (.inr ⟨i,.inl ⟨lo,hi⟩⟩))

theorem number (s : AllocFrame m n) (i : Slot) (h : j < 2048) :
    blockNo n i j = blockNo m i j := by
  have slice : sameArea m n ((inodeAt i).toNat + 104) ((inodeAt i).toNat + 8296) :=
    fun x lo hi => s x (.inr (.inr ⟨i,.inr ⟨lo,hi⟩⟩))
  have := inodeAt_val i
  have := i.isLt
  have := Pipes.small_add (a := inodeAt i) (i := 104 + 4*j) (by omega)
  rw [blockNo,slice.load _ _ (by unfold num; omega) (by unfold num; omega) (by omega)]
  rfl

theorem own (s : AllocFrame m n) (i : Slot) (j b : Nat) : owns n i j b ↔ owns m i j b := by
  by_cases hj : j < 2048
  · rw [owns,owns,s.number i hj]
  · simp only [owns,hj,false_and]

theorem size (s : AllocFrame m n) (i : Slot) : fileSize n i = fileSize m i := by
  have := inodeAt_val i
  have := i.isLt
  have loc : (inodeAt i+8).toNat = (inodeAt i).toNat+8 :=
    Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  rw [fileSize,sizeWord,(s.header i).load _ _ (by omega) (by omega) (by omega)]
  rfl

theorem inv (s : AllocFrame m n) (h : RamfsInvariants m) : RamfsInvariants n := by
  have poolLen : sameArea m n 0x20d008 0x20d010 := fun x l u => s x (.inl ⟨l,u⟩)
  have bits : sameArea m n 0x4292e8 0x629300 := fun x l u => s x (.inr (.inl ⟨l,u⟩))
  have wc : wordCount n = wordCount m := by
    rw [wordCount,poolLen.load _ _ (by decide) (by decide) (by decide)]; rfl
  have ct : capacity n = capacity m := by rw [capacity,wc]; rfl
  have gen (i : Slot) : generation n i = generation m i := by
    have := inodeAt_val i; have := i.isLt
    exact (s.header i).load _ _ (by omega) (by omega) (by omega)
  constructor
  · rw [wc,hint,bits.load _ _ (by decide) (by decide) (by decide)]; exact h.cursor
  · intro i; rw [s.size]; exact h.size i
  · intro i nz
    have := inodeAt_val i; have := i.isLt
    have loc : (inodeAt i+24).toNat = (inodeAt i).toNat+24 :=
      Pipes.small_add (a:=inodeAt i) (i:=24) (by omega)
    rw [gen] at nz
    rw [parent,(s.header i).load _ _ (by omega) (by omega) (by omega)]
    exact h.parents i nz
  · intro i j b own
    rw [s.own] at own
    rw [gen,s.size,ct]
    exact h.valid own
  · intro i j u v b x y
    exact h.unique ((s.own i j b).mp x) ((s.own u v b).mp y)
  · intro b nz le
    rw [ct] at le
    have cap : capacity m ≤ 262144*64 := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    have loc : (num (0x429300 + 8*((b-1)/64))).toNat = 0x429300 + 8*((b-1)/64) := by
      rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have mark : marked n b ↔ marked m b := by
      rw [marked,marked,bits.load _ _ (by omega) (by omega) (by decide)]
    rw [mark,h.bitmap b nz le]
    exact exists_congr fun i => exists_congr fun j => (s.own i j b).symm
end AllocFrame
end JobChannel.HTTPS.Agent.Low.Ramfs
