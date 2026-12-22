import Kernel.Proofs.ProcessPipeCall

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {s : TraceStates} {k d n t j u : Nat} {p q : Rings.Pipe} {w v : Bool}
  {xs ys : List UInt8} {i : Slot} {a : KernelArtifact}

theorem transferOrder (h : Rings.Transfer s k d p w xs) :
    if w then Rings.count s (k+d) p < Rings.count s (k+(d+1)) p
    else Rings.count s (k+(d+1)) p < Rings.count s (k+d) p := by
  obtain ⟨_,nonempty,eq⟩ := h
  have len : xs.length ≠ 0 := fun e => nonempty (List.eq_nil_of_length_eq_zero e)
  cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq ⊢ <;>
    rw [eq,List.length_ofFn] at len <;> omega

theorem changed (h : Rings.Transfer s k d p w xs) : Rings.changed s k d p := by
  have ord := transferOrder h
  exact ⟨h.1,by split at ord <;> omega⟩

theorem commitUnique (step : Rings.Step s k (t-k)) (h : Commit s k t p w xs)
    (g : Commit s k t q v ys) : p = q ∧ w = v ∧ xs = ys := by
  have eq := step.single p q (changed h.2) (changed g.2)
  subst q
  have ord := transferOrder h.2
  have ord' := transferOrder g.2
  have same : w = v := by
    cases w <;> cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ord ord' ⊢ <;>
      first | rfl | omega
  subst v
  refine ⟨rfl,rfl,?_⟩
  have h' := h.2.2.2
  have g' := g.2.2.2
  cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h' g' <;> exact h'.trans g'.symm

def responsible (s : TraceStates) (k t : Nat) (z : Slot × Nat) : Prop :=
  ∃ p w xs, Commit s k t p w xs ∧ z.1 = owner p w ∧ User s z.2 z.1 ∧
    z.2 < t ∧ Away s z.1 z.2 (t+1)

noncomputable def who (s : TraceStates) (k : Nat) : Attribution := by
  classical
  exact fun t => if h : ∃ z, responsible s k t z then h.choose else (0,0)

theorem whoEq (step : Rings.Step s k (t-k)) (c : Commit s k t p w xs)
    (role : i = owner p w) (user : User s j i) (past : j < t)
    (away : Away s i j (t+1)) : who s k t = (i,j) := by
  have existsIssue : ∃ z, responsible s k t z := ⟨(i,j),p,w,xs,c,role,user,past,away⟩
  have r : responsible s k t (who s k t) := by
    rw [who,dite_eq_left existsIssue]
    exact existsIssue.choose_spec
  obtain ⟨q,v,ys,other,side,prev,earlier,gap⟩ := r
  obtain ⟨rfl,rfl,_⟩ := commitUnique step c other
  have slot : (who s k t).1 = i := side.trans role.symm
  rw [slot] at prev gap
  refine Prod.ext slot ?_
  have l : ¬ (who s k t).2 < j := fun lt => gap j lt (by omega) user
  have r : ¬ j < (who s k t).2 := fun lt => away _ lt (by omega) prev
  exact Nat.le_antisymm (Nat.le_of_not_lt r) (Nat.le_of_not_lt l)

end Kernel.Proofs.Direct.ProcessPipeCall
