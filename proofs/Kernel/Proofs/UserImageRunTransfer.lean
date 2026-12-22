import Kernel.Proofs.UserImageRunSubpage
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s d : Fin 16} {n k : Nat} {m r t : Ram} {p a b : Addr}

theorem Slice.member (h : Slice s a n) (hp : Window a.toNat n p) :
    (c6iMetalLayout.slotRange s).contains p :=
  ⟨Nat.le_trans h.lo hp.1,Nat.lt_of_lt_of_le hp.2 h.hi⟩

theorem slot_outside (ne : s ≠ d) (hp : (c6iMetalLayout.slotRange s).contains p) :
    ¬ (c6iMetalLayout.slotRange d).contains p := by
  intro hit
  have apart := c6iMetalLayout_valid.slotsPairwiseDisjoint s d ne
  unfold PhysRange.disjoint at apart
  unfold PhysRange.contains at hp hit
  omega

theorem Transfer.source (h : Transfer b a n m r) (ne : s ≠ d) (dst : Slice d b n) :
    Frame (c6iMetalLayout.slotRange s).contains m r := by
  apply h.frame.mono
  intro p hp
  have := UserState.slot_high hp
  exact ⟨by unfold Window; omega,fun h => slot_outside ne hp (dst.member h)⟩

theorem Transfer.backed (h : Transfer b a n m r) (src : Slice s a n)
    (parent : SlotBacked m s) (child : SlotBacked m d) : SlotBacked r d := by
  intro p hp
  change (c6iMetalLayout.slotRange d).contains p at hp
  have bound := UserState.slot_high hp
  by_cases hit : Window b.toNat n p
  · let i := p.toNat - b.toNat
    have hi : i < n := by unfold i; unfold Window at hit; omega
    have eq : b + bump i = p := by
      unfold bump i
      rw [addr_eq,addr_sum _ _ (by unfold Window at hit; omega)]
      unfold Window at hit
      omega
    rw [← eq,h.copied i hi]
    exact parent _ (src.byte hi)
  · rw [h.frame p ⟨by unfold Window; omega,hit⟩]
    exact child p hp

theorem Transfer.tables (h : Transfer b a n m r) (dst : Slice d b n) (s : Fin 16) :
    Frame (SlotInit.pages s) m r := by
  apply h.frame.mono
  intro p hp
  have high := dst.high.lo
  have area := UserState.pages_area s p hp
  unfold BootPT.area at area
  unfold untouched Window
  omega

theorem Transfer.empty (m : Ram) (b a : Addr) : Transfer b a 0 m m :=
  ⟨fun _ hi => by omega,Frame.refl _⟩

theorem Transfer.append (first : Transfer b a n m r)
    (next : Transfer (b+bump n) (a+bump n) k r t)
    (ne : s ≠ d) (src : Slice s a (n+k)) (dst : Slice d b (n+k)) :
    Transfer b a (n+k) m t := by
  have bound := dst.high.hi
  have pos : (b + bump n).toNat = b.toNat + n := addr_sum _ _ (by omega)
  have initial : Slice d b n := ⟨dst.lo,by have := dst.hi; omega⟩
  constructor
  · intro j hj
    by_cases early : j < n
    · refine (next.frame _ ?_).trans (first.copied j early)
      have high := dst.high.lo
      unfold untouched Window bump
      unfold bump at pos
      rw [pos,addr_sum _ _ (by omega)]
      omega
    · have atOffset (x : Addr) : x + bump n + bump (j-n) = x + bump j := by
        rw [BitVec.add_assoc,bump_add,Nat.add_sub_cancel' (by omega : n ≤ j)]
      have eq := next.copied (j-n) (by omega)
      rw [atOffset,atOffset] at eq
      exact eq.trans (first.source ne initial _ (src.byte hj))
  · refine (first.frame.mono ?_).trans (next.frame.mono ?_)
    all_goals
      intro p hp
      unfold untouched Window at hp ⊢
      omega

end Kernel.Proofs.Direct.UserImage
