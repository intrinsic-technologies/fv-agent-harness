import Kernel.Proofs.UserImageRunCapacity
import Kernel.Proofs.UserStateLeaf

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def flat (s : Fin 16) (p j : Nat) := table s p + BitVec.ofNat 64 (8*j)
def col (j : Nat) : Fin 512 := ⟨j % 512, Nat.mod_lt _ (by decide)⟩
def small (s : Fin 16) (j : Nat) := c6iMetalLayout.slotBase s + bump (4096*j)
def large (s : Fin 16) (j : Nat) :=
  c6iMetalLayout.slotBase s + bump (userWindowSize + j*hugePageSize)

def PresentLarge (m : Ram) (s : Fin 16) (j : Nat) : Prop :=
  WordAt m (flat s 35 j) (large s j ||| 0xe7)

def Fits (m : Ram) (s d : Fin 16) : Prop :=
  ∀ j, hugePages d ≤ j → j < hugePages s → WordAt m (flat s 35 j) 0

variable {s d : Fin 16} {m r : Ram} {j : Nat}

theorem flat_cell (s : Fin 16) (p j : Nat) :
    flat s p j = cell s (p + j/512) (col j) := by
  unfold flat cell table col
  simp only [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2
  omega

theorem flat_valid (s : Fin 16) {p : Nat} (hp : p = 3 ∨ p = 35) (hj : j < 16384) :
    Inside Workspace (flat s p j) 8 := by
  rw [flat_cell]
  exact SlotInit.cell_valid s (by omega) _

theorem flat_inside (s : Fin 16) {p : Nat} (hp : p = 3 ∨ p = 35) (hj : j < 16384) :
    Inside (SlotInit.pages s) (flat s p j) 8 := by
  rw [flat_cell]
  exact SlotInit.cell_inside s (by omega) _

theorem index_eq (j : Nat) : j / 512 * 512 + (col j).val = j := by
  change j / 512 * 512 + j % 512 = j
  omega

theorem small_base (s : Fin 16) (j : Nat) : small s j = base4K s (j/512) (col j) := by
  rw [small,bump,base4K,index_eq,Nat.mul_comm 4096 j]

theorem large_base (s : Fin 16) (j : Nat) : large s j = base2M s (j/512) (col j) := by
  rw [large,bump,base2M,offset2M,index_eq]

theorem large_fit (s : Fin 16) (j : Nat) :
    offset2M (j/512) (col j) + hugePageSize ≤ hugeBytes s ↔ j < hugePages s := by
  rw [hugePages_fit]
  unfold offset2M col hugePageSize
  dsimp only
  omega

theorem small_leaf (tree : UserState.Tree m s) (hj : j < 16384) :
    WordAt m (flat s 3 j) 0 ∨ WordAt m (flat s 3 j) (small s j ||| 0x67) := by
  rw [flat_cell,small_base]
  exact tree.leaf4K ⟨j/512,by omega⟩ _ (by dsimp; omega)

theorem large_leaf (tree : UserState.Tree m s) (hj : j < 16384) :
    WordAt m (flat s 35 j) 0 ∨ j < hugePages s ∧ PresentLarge m s j := by
  unfold PresentLarge
  rw [flat_cell,large_base,← large_fit]
  exact tree.leaf2M _ _ (by omega)

theorem PresentLarge.ne (h : PresentLarge m s j) : ¬WordAt m (flat s 35 j) 0 := by
  intro z
  have eq := WordAt.unique h z
  generalize large s j = a at eq
  bv_kernel

theorem Fits.dest (h : Fits m s d) (hj : j < hugePages s) (present : PresentLarge m s j) :
    j < hugePages d :=
  Nat.lt_of_not_ge fun bad => present.ne (h j bad hj)

theorem Fits.frame (h : Fits m s d) (f : Frame (SlotInit.pages s) m r) : Fits r s d :=
  fun j lo hi => (h j lo hi).frame f
    (flat_inside s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))).byte

theorem large_install (tree : UserState.Tree m d) (hj : j < hugePages d) :
    UserState.Tree (memStore m (flat d 35 j) (large d j ||| 0xe7)) d := by
  rw [flat_cell,large_base]
  have bound := hugePages_bound d
  apply tree.write (by omega)
  rw [UserState.Word,ite_eq_right (by omega),UserState.LeafWord,ite_eq_right (by omega),
    Nat.add_sub_cancel_left]
  exact .inr ⟨(large_fit d j).mpr hj,rfl⟩

theorem small_install (tree : UserState.Tree m d) (hj : j < 16384) :
    UserState.Tree (memStore m (flat d 3 j) (small d j ||| 0x67)) d := by
  rw [flat_cell,small_base]
  apply tree.write (by omega)
  rw [UserState.Word,ite_eq_right (by omega),UserState.LeafWord,ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  exact .inr rfl

theorem clear_leaf (tree : UserState.Tree m d) {p : Nat} (hp : p = 3 ∨ p = 35)
    (hj : j < 16384) : UserState.Tree (memStore m (flat d p j) 0#64) d := by
  rw [flat_cell]
  apply tree.write (by omega)
  rw [UserState.Word,ite_eq_right (by omega)]
  exact .inl rfl

end Kernel.Proofs.Direct.UserImage
