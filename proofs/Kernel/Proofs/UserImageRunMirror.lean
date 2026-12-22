import Kernel.Proofs.UserImageRunTransfer
import Kernel.Proofs.UserMapRunClear

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure LeafPos where
  huge : Bool
  index : Nat
  valid : index < 16384

namespace LeafPos
def rank (l : LeafPos) := if l.huge then 16384 + l.index else l.index
def size (l : LeafPos) : Nat := if l.huge then 0x200000 else 4096
def offset (l : LeafPos) : Nat :=
  if l.huge then userWindowSize + l.index * hugePageSize else 4096 * l.index
def root (l : LeafPos) : Nat := if l.huge then 35 else 3
def addr (l : LeafPos) (s : Fin 16) := flat s l.root l.index
def pa (l : LeafPos) (s : Fin 16) := if l.huge then large s l.index else small s l.index
def value (l : LeafPos) (s : Fin 16) := l.pa s ||| (if l.huge then 0xe7 else 0x67)
def except (l : LeafPos) (s : Fin 16) (p : Addr) :=
  ¬Window (l.addr s).toNat 8 p ∧ untouched (l.pa s) l.size p

variable {l e : LeafPos}

theorem same (h : e.rank = l.rank) : e = l := by
  rcases e with ⟨b,i,hi⟩
  rcases l with ⟨c,j,hj⟩
  cases b <;> cases c <;> simp [rank] at * <;> omega

theorem tablePage (l : LeafPos) : l.root = 3 ∨ l.root = 35 := by
  unfold root
  split <;> simp

theorem addr_bounds (l : LeafPos) (s : Fin 16) :
    (l.addr s).toNat = (table s 3).toNat + 8*l.rank ∧
    0x1c10000 ≤ (l.addr s).toNat ∧ (l.addr s).toNat + 8 ≤ 0x2090000 := by
  have first := (table_geometry s (p := 3) (by decide)).1
  have lo := (SlotInit.bounds s 3 (by decide)).1
  have hp := l.tablePage
  have hi := l.valid
  have bound := cell_geometry s (p := l.root+l.index/512) (by omega) (col l.index)
  have eq := index_eq l.index
  rw [addr,flat_cell]
  unfold rank; unfold root at bound ⊢
  split <;> rename_i hb <;> simp [hb] at bound <;> omega

theorem inside (l : LeafPos) (s : Fin 16) : Inside (UserMap.leaves s) (l.addr s) 8 := by
  obtain ⟨eq,lo,hi⟩ := l.addr_bounds s
  have limit := l.valid
  have h : l.rank < 32768 := by unfold rank; split <;> omega
  exact ⟨by omega,by omega,fun p low up => by unfold UserMap.leaves Window; omega⟩

theorem pa_bounds (l : LeafPos) (s : Fin 16) :
    (l.pa s).toNat = (c6iMetalLayout.slotBase s).toNat + l.offset ∧
    2^32 ≤ (l.pa s).toNat ∧ (l.pa s).toNat + l.size < 2^64 := by
  have lo : 47*2^30 ≤ (c6iMetalLayout.slotBase s).toNat := (c6iMetalLayout_slotBounds s).1
  have hi : (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s ≤ 256*2^30 :=
    (c6iMetalLayout_slotBounds s).2.1
  have limit := l.valid
  unfold pa offset size large small userWindowSize hugePageSize bump
  split <;> rw [addr_sum _ _ (by omega)] <;> omega

theorem earlier (h : e.rank < l.rank) (s : Fin 16) :
    (e.pa s).toNat + e.size ≤ (l.pa s).toNat := by
  rw [(e.pa_bounds s).1,(l.pa_bounds s).1]
  have hi := e.valid
  have hj := l.valid
  unfold rank at h
  unfold offset size userWindowSize hugePageSize
  cases he : e.huge <;> cases hl : l.huge <;> simp [he,hl] at h ⊢ <;> omega

theorem earlier_word (h : e.rank < l.rank) (s : Fin 16) (i : Nat) (hi : i < 8) :
    l.except s (e.addr s + BitVec.ofNat 64 i) := by
  have old := e.addr_bounds s
  have cur := l.addr_bounds s
  have high := (l.pa_bounds s).2.1
  unfold except untouched Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem earlier_byte (h : e.rank < l.rank) (s : Fin 16) (i : Nat) (hi : i < e.size) :
    l.except s (e.pa s + bump i) := by
  have old := e.pa_bounds s
  have cur := l.addr_bounds s
  have bound := earlier h s
  unfold except untouched Window bump
  rw [addr_sum _ _ (by omega)]
  omega

end LeafPos

def Mirrored (s d : Fin 16) (m r : Ram) (l : LeafPos) : Prop :=
  (WordAt m (l.addr s) 0 ∧ WordAt r (l.addr d) 0) ∨
  (WordAt m (l.addr s) (l.value s) ∧ WordAt r (l.addr d) (l.value d) ∧
    Copied (l.pa s) (l.pa d) l.size m r)

theorem Mirrored.keep {s d : Fin 16} {m r t : Ram} {e l : LeafPos}
    (h : Mirrored s d m r e) (lt : e.rank < l.rank) (f : Frame (l.except d) r t) :
    Mirrored s d m t e := by
  rcases h with ⟨gone,zero⟩ | ⟨present,word,bytes⟩
  · exact .inl ⟨gone,zero.frame f (LeafPos.earlier_word lt d)⟩
  · exact .inr ⟨present,word.frame f (LeafPos.earlier_word lt d),
      fun i hi => (f _ (LeafPos.earlier_byte lt d i hi)).trans (bytes i hi)⟩

end Kernel.Proofs.Direct.UserImage
