import Kernel.Proofs.PrepMemoryRoles

namespace Kernel.Proofs.Direct.PrepMemory

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r : Ram}
variable {p : Addr}

def clear (a b : Nat) (r : Ram) : Ram := ramWriteZeros r (BitVec.ofNat 64 a) (b-a)

def clearGaps (w : InitialWorld) (r : Ram) : Ram :=
  let r := clear 0x20d210 0x803000 r
  let r := clear 0x804000 0x900000 r
  let r := clear (0x900000+w.elfService.size) 0xb00000 r
  let r := clear (0xb00000+w.elfTools.size) 0xd00000 r
  clear (0xd00000+w.elfController.size) 0x1200000 r

def inRole (w : InitialWorld) (p : Addr) : Prop :=
  (0x900000 ≤ p.toNat ∧ p.toNat < 0x900000+w.elfService.size) ∨
  (0xb00000 ≤ p.toNat ∧ p.toNat < 0xb00000+w.elfTools.size) ∨
  (0xd00000 ≤ p.toNat ∧ p.toNat < 0xd00000+w.elfController.size)

def gap (w : InitialWorld) (p : Addr) : Prop :=
  low p ∧ ¬ bootScratch.contains p ∧ ¬ inRole w p

instance (w : InitialWorld) (p : Addr) : Decidable (gap w p) := by
  unfold gap low inRole PhysRange.contains
  infer_instance

theorem peek_clear (a b : Nat) (r : Ram) (p : Addr) (le : a ≤ b) (fit : b < 2^64) :
    peek (clear a b r) p = if a ≤ p.toNat ∧ p.toNat < b then some 0 else peek r p := by
  rw [clear,writeZeros_eq,addr_nat (by omega),peek_put _ _ _ _ _ (by omega),
    Nat.add_sub_cancel' le]

theorem peek_gaps (hw : valid w) (r : Ram) (p : Addr) :
    peek (clearGaps w r) p = if gap w p then some 0 else peek r p := by
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have bc := hw.1.controllerElfValid.2.1
  unfold clearGaps
  dsimp only
  rw [peek_clear _ _ _ p (by omega) (by decide),peek_clear _ _ _ p (by omega) (by decide),
    peek_clear _ _ _ p (by omega) (by decide),peek_clear _ _ _ p (by decide) (by decide),
    peek_clear _ _ _ p (by decide) (by decide)]
  have stage : bootScratch.contains p ↔ 0x803000 ≤ p.toNat ∧ p.toNat < 0x804000 := Iff.rfl
  have split_gap : gap w p ↔
      (0xd00000 + w.elfController.size ≤ p.toNat ∧ p.toNat < 0x1200000) ∨
      (0xb00000 + w.elfTools.size ≤ p.toNat ∧ p.toNat < 0xd00000) ∨
      (0x900000 + w.elfService.size ≤ p.toNat ∧ p.toNat < 0xb00000) ∨
      (0x804000 ≤ p.toNat ∧ p.toNat < 0x900000) ∨
      (0x20d210 ≤ p.toNat ∧ p.toNat < 0x803000) := by
    unfold gap inRole low
    rw [stage]
    omega
  split
  · exact (ite_eq_left (split_gap.mpr (.inl (by assumption)))).symm
  split
  · exact (ite_eq_left (split_gap.mpr (.inr (.inl (by assumption))))).symm
  split
  · exact (ite_eq_left (split_gap.mpr (.inr (.inr (.inl (by assumption)))))).symm
  split
  · exact (ite_eq_left (split_gap.mpr (.inr (.inr (.inr (.inl (by assumption))))))).symm
  split
  · exact (ite_eq_left (split_gap.mpr (.inr (.inr (.inr (.inr (by assumption))))))).symm
  exact (ite_eq_right fun h => by have := split_gap.mp h; omega).symm

theorem Preserved.gaps (k : Preserved w l m r) (hw : valid w) :
    Preserved w l m (clearGaps w r) := by
  apply k.lowWrite
  intro p hp
  rw [peek_gaps hw, ite_eq_right (fun hit => hp hit.1)]

def blank (m : Ram) : Ram := zeroPhysRange ⟨0x20d210,0x1200000-0x20d210⟩ m

theorem blank_zero (m : Ram) (hp : low p) : peek (blank m) p = some 0 := by
  unfold blank
  rw [peek_zero_range _ _ _ (by decide)]
  exact ite_eq_left hp

theorem peek_roles (hw : valid w) (m : Ram) (p : Addr) :
    peek (roleBlock w m) p =
      if 0xd00000 ≤ p.toNat ∧ p.toNat < 0xd00000 + w.elfController.size then
        some (w.elfController.get! (p.toNat - 0xd00000))
      else if 0xb00000 ≤ p.toNat ∧ p.toNat < 0xb00000 + w.elfTools.size then
        some (w.elfTools.get! (p.toNat - 0xb00000))
      else if 0x900000 ≤ p.toNat ∧ p.toNat < 0x900000 + w.elfService.size then
        some (w.elfService.get! (p.toNat - 0x900000))
      else peek m p := by
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have bc := hw.1.controllerElfValid.2.1
  simp only [roleBlock,writeBytes_eq,BitVec.reduceToNat]
  rw [peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega)]

theorem gaps_agree (hw : valid w) (m r : Ram) (hp : low p) (out : ¬ bootScratch.contains p) :
    peek (clearGaps w (roleBlock w r)) p = peek (roleBlock w (blank m)) p := by
  rw [peek_gaps hw,peek_roles hw,peek_roles hw,blank_zero _ hp]
  by_cases hg : gap w p
  · rw [ite_eq_left hg]
    have miss := hg.2.2
    unfold inRole at miss
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [ite_eq_right hg]
    have inside : inRole w p := by
      by_cases hit : inRole w p
      · exact hit
      · exact False.elim (hg ⟨hp,out,hit⟩)
    unfold inRole at inside
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split <;> first | rfl | omega

def relocateAll (l : Loader) (w : InitialWorld) (m : Ram) : Ram :=
  let r := consumeKey l w m
  let r := clearWorkspace r
  clearGaps w (moveRoles l w r)

theorem relocateAll_post (hw : valid w) (h : l.Valid w e m) :
    Preserved w l m (relocateAll l w m) ∧
    ∀ s : Ram, Frame low (clearWorkspace (roleBlock w (blank s))) (relocateAll l w m) := by
  have d := consumeKey_post hw h
  obtain ⟨pres,stage⟩ := moveRoles_post hw h d
  refine ⟨pres.gaps hw,?_⟩
  intro s p hp
  unfold relocateAll
  dsimp only
  by_cases inside : bootScratch.contains p
  · rw [peek_gaps hw,ite_eq_right (fun hit => hit.2.1 inside)]
    exact stage _ p inside
  · rw [moveRoles_eq hw h d,gaps_agree hw s _ hp inside]
    exact (clearWorkspace_frame _ p inside).symm

end Kernel.Proofs.Direct.PrepMemory
