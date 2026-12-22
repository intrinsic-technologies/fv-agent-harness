import Kernel.Proofs.FamilyWait4Join
import Kernel.Proofs.UserCopyRunBuffers
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.FamilyWait4
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Addr} {k : Nat} {x : View} {m m' : Ram} {i : Fin 16}

def Below (S p : Addr) : Prop := S.toNat - 512 ≤ p.toNat ∧ p.toNat < S.toNat

def FreeWin (k : Nat) (p : Addr) : Prop := (slot k).toNat ≤ p.toNat ∧ p.toNat < (slot k).toNat + 12

theorem push_frame (stack : Stack S) (x : View) :
    Frame (fun p => ¬ Below S p) x.ram (pushRam S x) := by
  rcases stack with rfl | rfl | rfl <;>
  · unfold pushRam
    repeat (refine Frame.afterWrite _ _ _ ?_ ?_ ?_)
    all_goals first
      | exact Frame.refl _
      | decide
      | (intro p hp lo hi
         unfold Below at hp
         simp only [BitVec.reduceToNat,BitVec.reduceSub] at lo hi hp
         omega)

theorem stores_frame (stack : Stack S) (m : Ram) (a : BitVec 32) (b c : Addr) :
    Frame (fun p => ¬ Below S p) m
      (memStore (memStore (memStore m (S - 52) a) (S - 80) b) (S - 96) c) := by
  rcases stack with rfl | rfl | rfl <;>
  · repeat (refine Frame.afterWrite _ _ _ ?_ ?_ ?_)
    all_goals first
      | exact Frame.refl _
      | decide
      | (intro p hp lo hi
         unfold Below at hp
         simp only [BitVec.reduceToNat,BitVec.reduceSub] at lo hi hp
         omega)

theorem free_frame (hk : k < 16) (m : Ram) : Frame (fun p => ¬ FreeWin k p) m (freeRam m k) := by
  have e := slot_toNat hk
  have e8 : (slot k + 8).toNat = 0x20d4c0 + 912 * k + 8 := slot_off_toNat hk 8 (by omega)
  unfold freeRam
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_) ?_ ?_
  · rw [e]; omega
  · intro p hp lo hi
    unfold FreeWin at hp
    rw [e] at lo hi hp
    omega
  · rw [e8]; omega
  · intro p hp lo hi
    unfold FreeWin at hp
    rw [e8] at lo hi
    rw [e] at hp
    omega

theorem saved_stores (stack : Stack S) (sv : Saved S x m) (a : BitVec 32) (b c : Addr) :
    Saved S x (memStore (memStore (memStore m (S - 52) a) (S - 80) b) (S - 96) c) := by
  rcases stack with rfl | rfl | rfl <;>
  · obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := sv
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (disch := decide +kernel) only [read_past] <;> assumption

theorem saved_away (stack : Stack S) (sv : Saved S x m)
    (fr : Frame (fun p => ¬ UserCopy.Bulk.scratch (S - 168) p ∧
      ¬ (c6iMetalLayout.slotRange i).contains p) m m') : Saved S x m' := by
  have inside (q : Addr) (lo : (S - 48).toNat ≤ q.toNat) (hi : q.toNat + 8 ≤ S.toNat + 8)
      (stk : 0x1220000 ≤ q.toNat ∧ q.toNat + 8 ≤ 0x1240000) :
      Inside (fun p => ¬ UserCopy.Bulk.scratch (S - 168) p ∧
        ¬ (c6iMetalLayout.slotRange i).contains p) q (64/8) := by
    refine ⟨by omega,by omega,fun p plo phi => ⟨?_,fun c => ?_⟩⟩
    · unfold UserCopy.Bulk.scratch Window
      rcases stack with rfl | rfl | rfl <;>
        simp only [BitVec.reduceToNat,BitVec.reduceSub] at lo ⊢ <;> omega
    · have := UserCopy.Bulk.slot_high c
      omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := sv
  rcases stack with rfl | rfl | rfl <;>
  · exact ⟨(fr.load (inside _ (by decide) (by decide) (by decide))).trans h0,
      (fr.load (inside _ (by decide) (by decide) (by decide))).trans h1,
      (fr.load (inside _ (by decide) (by decide) (by decide))).trans h2,
      (fr.load (inside _ (by decide) (by decide) (by decide))).trans h3,
      (fr.load (inside _ (by decide) (by decide) (by decide))).trans h4,
      (fr.load (inside _ (by decide) (by decide) (by decide))).trans h5,
      (fr.load (inside _ (by decide) (by decide) (by decide))).trans h6⟩

theorem pages_away (stack : Stack S) {p : Addr} (hp : SlotInit.pages i p) : ¬ Below S p := by
  have : ∀ j : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 j).toNat := by decide
  have := this i
  unfold SlotInit.pages Window at hp
  unfold Below
  rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega

theorem layout_away (stack : Stack S) {p : Addr} (hp : UserMap.layoutArea p) : ¬ Below S p := by
  unfold UserMap.layoutArea Window at hp
  unfold Below
  rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega

theorem range_away (stack : Stack S) {p : Addr} (hp : (c6iMetalLayout.slotRange i).contains p) :
    ¬ Below S p := by
  have := UserCopy.Bulk.slot_high hp
  unfold Below
  rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega

end Kernel.Proofs.Direct.FamilyWait4
