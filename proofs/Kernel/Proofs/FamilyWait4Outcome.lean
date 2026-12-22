import Kernel.Proofs.FamilyWait4Body

namespace Kernel.Proofs.Direct.FamilyWait4
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

variable {base : Regs} {m : Ram} {p si : Addr} {w : View}

def firstZombie (m : Ram) (p si : Addr) : Nat → Nat → Option Nat
  | 0, _ => none
  | left+1, k => if Selected m p si k ∧ stateAt m k = 3 then some k
      else firstZombie m p si left (k+1)

def anySelected (m : Ram) (p si : Addr) : Nat → Nat → Bool
  | 0, _ => false
  | left+1, k => decide (Selected m p si k) || anySelected m p si left (k+1)

theorem firstZombie_spec : ∀ (left k j : Nat), firstZombie m p si left k = some j →
    k ≤ j ∧ j < k + left ∧ Selected m p si j ∧ stateAt m j = 3
  | 0, k, j, h => by simp [firstZombie] at h
  | left+1, k, j, h => by
    unfold firstZombie at h
    by_cases c : Selected m p si k ∧ stateAt m k = 3
    · rw [ite_eq_left c] at h
      cases h
      exact ⟨Nat.le_refl _,by omega,c.1,c.2⟩
    · rw [ite_eq_right c] at h
      obtain ⟨lo,hi,sel,z⟩ := firstZombie_spec left (k+1) j h
      exact ⟨by omega,by omega,sel,z⟩

theorem scan_zombie : ∀ (left k : Nat) (found : Bool) (j : Nat),
    firstZombie m p si left k = some j → Scan base m p si left k found w → Zombie base m j w
  | 0, k, found, j, h, _ => by simp [firstZombie] at h
  | left+1, k, found, j, h, s => by
    unfold firstZombie at h
    change (if Selected m p si k ∧ stateAt m k = 3 then Zombie base m k w
      else Scan base m p si left (k+1) (found || decide (Selected m p si k)) w) at s
    by_cases c : Selected m p si k ∧ stateAt m k = 3
    · rw [ite_eq_left c] at h s
      cases h
      exact s
    · rw [ite_eq_right c] at h s
      exact scan_zombie left (k+1) _ j h s

theorem scan_ended : ∀ (left k : Nat) (found : Bool),
    firstZombie m p si left k = none → Scan base m p si left k found w →
    Ended base m (found || anySelected m p si left k) w
  | 0, k, found, _, s => by
    change Ended base m found w at s
    simpa [anySelected] using s
  | left+1, k, found, h, s => by
    unfold firstZombie at h
    change (if Selected m p si k ∧ stateAt m k = 3 then Zombie base m k w
      else Scan base m p si left (k+1) (found || decide (Selected m p si k)) w) at s
    by_cases c : Selected m p si k ∧ stateAt m k = 3
    · rw [ite_eq_left c] at h
      cases h
    · rw [ite_eq_right c] at h s
      have e := scan_ended left (k+1) _ h s
      unfold anySelected
      rw [Bool.or_assoc] at e
      exact e

end Kernel.Proofs.Direct.FamilyWait4
