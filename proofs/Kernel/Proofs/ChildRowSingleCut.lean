import Kernel.Proofs.ChildRowSingleSpec
import Kernel.Proofs.ChildRowFrame

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true

variable {s : TraceStates} {u v : Nat}

theorem singleOfSteps (steps : ∀ t, u ≤ t → t < v →
    ∃ o, SingleStep (s u).cpu.external t (s t) (s (t+1)) o) (p : Fin 16) :
    Single s p u v := by
  have upTo (z : Nat) (lo : u ≤ z) (hi : z ≤ v) :
      Frame (Window (Pipe.dataAddr p).toNat 4096) (s u).cpu.external (s z).cpu.external ∧
      word s p z 16 ≤ word s p u 16 := by
    induction z with
    | zero =>
      have eq : u = 0 := by omega
      rw [eq]
      exact ⟨.refl _,Nat.le_refl _⟩
    | succ z ih =>
      rcases Nat.eq_or_lt_of_le lo with eq | lt
      · rw [eq]
        exact ⟨.refl _,Nat.le_refl _⟩
      have early : u ≤ z := by omega
      obtain ⟨fr,le⟩ := ih early (by omega)
      obtain ⟨_,edge⟩ := steps z early hi
      obtain ⟨next,noninc,_⟩ := edge s rfl rfl p
      exact ⟨fr.trans next,Nat.le_trans noninc le⟩
  have later (t : Nat) (lo : u ≤ t) (change : word s p (t+1) 16 ≠ word s p t 16)
      (z : Nat) (low : t+1 ≤ z) (high : z ≤ v) :
      word s p z 16 < word s p u 16 ∧ word s p z 12 = word s p (t+1) 12 := by
    induction z with
    | zero => omega
    | succ z ih =>
      rcases Nat.eq_or_lt_of_le low with eq | lt
      · have same : z = t := by omega
        subst z
        obtain ⟨_,edge⟩ := steps t lo high
        have drop := Nat.lt_of_le_of_ne (edge s rfl rfl p).2.1 change
        exact ⟨Nat.lt_of_lt_of_le drop (upTo t lo (by omega)).2,rfl⟩
      obtain ⟨less,head⟩ := ih (by omega) (by omega)
      obtain ⟨_,edge⟩ := steps z (by omega) high
      rw [countEq s p u] at less
      obtain ⟨cnt,hd⟩ := (edge s rfl rfl p).2.2 (Nat.ne_of_lt less)
      rw [cnt,hd,countEq s p u]
      exact ⟨less,head⟩
  have before (t z : Nat) (early : u ≤ t) (lt : t < z) (hi : z < v)
      (change : word s p (t+1) 16 ≠ word s p t 16) :
      word s p (z+1) 16 = word s p z 16 := by
    have less := (later t early change z lt (Nat.le_of_lt hi)).1
    rw [countEq s p u] at less
    obtain ⟨_,edge⟩ := steps z (by omega) hi
    exact ((edge s rfl rfl p).2.2 (Nat.ne_of_lt less)).1
  intro t lo hi change
  refine ⟨(upTo t lo (Nat.le_of_lt hi)).1,(later t lo change v hi (Nat.le_refl _)).2.symm,?_⟩
  intro z low high diff
  rcases Nat.lt_trichotomy z t with lt | eq | gt
  · exact (change (before z t low lt hi diff)).elim
  · exact eq
  · exact (diff (before t z lo gt high change)).elim

end Kernel.Proofs.Direct.ChildRow
