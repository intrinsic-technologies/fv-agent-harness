import Kernel.Proofs.UserCopyRunMapping
import Kernel.Proofs.HighCopyPosition
import Kernel.Proofs.UserCopyRunChunk

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace Leaf
variable {m r : Ram} {i : Fin 16} {huge wr : Bool} {va stop : Addr}

theorem Permitted.frame (h : Permitted huge wr m i va stop) (b : Bounds huge va stop)
    (f : Frame (SlotInit.pages i) m r) : Permitted huge wr r i va stop := by
  intro p lo hi align
  have t : Bounds huge p stop := ⟨Nat.le_trans b.lo lo,align,hi,b.hi⟩
  exact (t.test_frame f wr).trans (h p lo hi align)

theorem Allowed.frame (h : Allowed m wr i va stop) (lt : va.toNat < stop.toNat)
    (f : Frame (SlotInit.pages i) m r) : Allowed r wr i va stop := by
  rcases h with ⟨lo,hi,ok⟩ | ⟨lo,hi,ok⟩
  · exact .inl ⟨lo,hi,ok.frame (page_bounds lo lt hi) f⟩
  · exact .inr ⟨lo,hi,ok.frame (page_bounds lo lt (Nat.le_trans hi (cap_limit i))) f⟩

end Leaf

namespace Bulk

structure Span (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) : Prop where
  fit : va.toNat + len.toNat < 2^64
  allowed : Leaf.Allowed m wr i va (va+len)

def amount (va len : Addr) (j : Nat) := chunk (va+bump j) (len-bump j)

structure Piece (m : Ram) (i : Fin 16) (va len : Addr) (j n : Nat) (p : Addr) : Prop where
  positive : 0 < n
  fit : j+n ≤ len.toNat
  size : n ≤ 4096 - (va.toNat+j)%4096
  access : userByteAddress m i (va.toNat+j) true p

variable {m r : Ram} {i : Fin 16} {wr : Bool} {va len p q : Addr} {j k n : Nat}

theorem remaining (le : j ≤ len.toNat) : (len-bump j).toNat = len.toNat-j := by
  have h : (bump j).toNat = j := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le len.isLt)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h]; exact le),h]

theorem pending (lt : j < len.toNat) : len-bump j ≠ 0 := by
  intro eq
  have := remaining (Nat.le_of_lt lt)
  rw [eq] at this
  change 0 = len.toNat-j at this
  omega

theorem amount_fit (va : Addr) (lt : j < len.toNat) :
    0 < amount va len j ∧ j + amount va len j ≤ len.toNat := by
  obtain ⟨a,b,_⟩ := chunk_bounds (va+bump j) (pending lt)
  rw [remaining (Nat.le_of_lt lt)] at b
  exact ⟨a,by unfold amount; omega⟩

theorem Span.piece (h : Span m wr i va len) (lt : j < len.toNat)
    (tree : UserState.Tree r i) (f : Frame (SlotInit.pages i) m r) :
    Piece r i va len j (amount va len j) (UserMap.translatePA m i (va+bump j)) := by
  have fit := h.fit
  have endEq : (va+len).toNat = va.toNat+len.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt fit]
  have atEq : (va+bump j).toNat = va.toNat+j := addr_sum _ _ (by omega)
  have ok := h.allowed.frame (by omega) f
  obtain ⟨pos,bound⟩ := amount_fit va lt
  refine ⟨pos,bound,?_,?_⟩
  · rw [← atEq]
    exact (chunk_bounds (va+bump j) (pending lt)).2.2
  · rw [← atEq,← (UserMap.translate_frame (va+bump j) f).1]
    exact ok.byte tree (by omega) (by omega)

theorem Span.ordered (h : Span m wr i va len) (tree : UserState.Tree r i)
    (first : userByteAddress r i (va.toNat+k) true q)
    (next : userByteAddress r i (va.toNat+j) true p)
    (lt : k < j) (last : j < len.toNat) : q.toNat < p.toNat := by
  rw [HighCopy.position tree.holds first,HighCopy.position tree.holds next]
  have endEq : (va+len).toNat = va.toNat+len.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt h.fit]
  rcases h.allowed with ⟨lo,hi,_⟩ | ⟨lo,_,_⟩
  · change 2^32 ≤ va.toNat at lo
    change (va+len).toNat ≤ 0x104000000 at hi
    unfold hugeVaBase USER_VA_BASE
    split <;> split <;> omega
  · change 0x200000000 ≤ va.toNat at lo
    unfold hugeVaBase
    split <;> split <;> omega

theorem Piece.bounds (c : Piece m i va len j n p) :
    (c6iMetalLayout.slotBase i).toNat ≤ p.toNat ∧
    p.toNat+n ≤ (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i := by
  obtain ⟨lo,hi⟩ := userByteAddress_in_slot c.access
  have size := c.size
  have pos := c.positive
  have last := (userByteAddress_in_slot (HighCopy.chunk_byte (i := n-1) c.access (by omega))).2
  change p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i at hi
  change (p+bump (n-1)).toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i at last
  have bound : (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i ≤ 2^38 :=
    (c6iMetalLayout_slotBounds i).2.1
  rw [bump,addr_sum _ _ (by omega)] at last
  exact ⟨lo,by omega⟩

theorem Piece.high (c : Piece m i va len j n p) : 2^32 ≤ p.toNat :=
  Nat.le_trans (by decide : 2^32 ≤ 47*2^30) (Nat.le_trans (c6iMetalLayout_slotBounds i).1 c.bounds.1)

theorem Piece.window (c : Piece m i va len j n p) (a : Addr) (ha : Window p.toNat n a) :
    (c6iMetalLayout.slotRange i).contains a := by
  change (c6iMetalLayout.slotBase i).toNat ≤ a.toNat ∧
    a.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
  exact ⟨Nat.le_trans c.bounds.1 ha.1,Nat.lt_of_lt_of_le ha.2 c.bounds.2⟩

end Bulk
end Kernel.Proofs.Direct.UserCopy
