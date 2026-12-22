import Kernel.Proofs.TrapLandingReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n i j : Nat}
variable {b c x : PlatformState} {o : StepObs} {P : Check} {R : Resume.Post}

def Checked (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k a d r => P k a d r ∨
    (Masked a ∧ Edge e sig k (normalized a) d r ∧ P k (normalized a) d r)

omit [Kernel.Proofs.NetworkConfig] in
theorem Checked.live (h : Checked e sig P i b c o)
    (tr : ∀ {k a d r}, P k a d r → Live.Tracked w e sig k a d r) :
    Live.Tracked w e sig i b c o := by
  rcases h with p | ⟨m,_,p⟩
  · exact tr p
  · exact m.tracked (tr p)

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.detour (h : Masked b)
    (det : Resume.Detour e sig P i (normalized b) j c) :
    Resume.Detour e sig (Checked e sig P) i b j c := by
  cases det with
  | one edge chk => exact .one (h.edge edge) (.inr ⟨h,edge,chk⟩)
  | two edge chk ret leave => exact .two (h.edge edge) (.inr ⟨h,edge,chk⟩) ret (.inl leave)

private def Result (n : Nat) (R : Resume.Post) : Resume.Post := fun j c =>
  R j c ∨ (n = 0 ∧ Masked c ∧ R j (normalized c))

omit [Kernel.Proofs.NetworkConfig] in
private theorem transport (plan : Resume.PlanCost e sig P n i b R) :
    ∀ {x}, b = normalized x → Masked x →
      Resume.PlanCost e sig (Checked e sig P) n i x (Result n R) := by
  induction plan with
  | here result =>
    rintro x rfl h
    exact .here (.inr ⟨rfl,h,result⟩)
  | @segment A G Inv Next Done a i b R init normal pauses rank down zero post =>
    rintro x rfl h
    let gate : Resume.Gate := fun j y => if j = i then G j (normalized y) else G j y
    let cursor : Resume.Assertion A := fun z j y =>
      (j = i ∧ z = a ∧ y = x) ∨ (i < j ∧ Inv z j y)
    have start : cursor a i x := .inl ⟨rfl,rfl,rfl⟩
    refine .segment (G := gate) (Next := Next) (Done := Done)
      start ?_ ?_ rank down zero ?_
    · rintro z j y (⟨rfl,rfl,rfl⟩ | ⟨lt,atY⟩) more ng
      · simp only [gate,ite_true] at ng
        obtain ⟨z',d,o,mv,edge,chk,fwd,carry⟩ := normal init more ng
        unfold Resume.Carries at carry
        rw [normalize_raise] at carry
        exact ⟨z',d,o,mv,h.edge edge,.inr ⟨h,edge,chk⟩,
          .inr ⟨Nat.lt_succ_self _,fwd⟩,carry⟩
      · simp only [gate,ite_eq_right (Nat.ne_of_gt lt)] at ng
        obtain ⟨z',d,o,mv,edge,chk,fwd,carry⟩ := normal atY more ng
        exact ⟨z',d,o,mv,edge,.inl chk,.inr ⟨Nat.lt_succ_of_lt lt,fwd⟩,carry⟩
    · rintro z j y (⟨rfl,rfl,rfl⟩ | ⟨lt,atY⟩) more go
      · simp only [gate,ite_true] at go
        obtain ⟨l,d,det,fwd,spent⟩ := pauses init more go
        unfold Resume.Consumes at spent
        rw [normalize_raise] at spent
        exact ⟨l,d,h.detour det,.inr ⟨det.lt,fwd⟩,spent⟩
      · simp only [gate,ite_eq_right (Nat.ne_of_gt lt)] at go
        obtain ⟨l,d,det,fwd,spent⟩ := pauses atY more go
        exact ⟨l,d,det.map (fun _ _ _ _ _ chk => .inl chk),
          .inr ⟨Nat.lt_trans lt det.lt,fwd⟩,spent⟩
    · rintro z j y done (⟨rfl,rfl,rfl⟩ | ⟨_,atY⟩)
      · exact .inr ⟨zero done,h,post done init⟩
      · exact .inl (post done atY)
  | @bind n m i b R S _ cont ih next =>
    intro x eq h
    apply (ih eq h).bind
    rintro j c (res | ⟨empty,mask,res⟩)
    · exact ((cont res).map (Q := Checked e sig P) (fun _ _ _ _ _ chk => .inl chk)).weaken
        (fun p => .inl p)
    · apply (next res rfl mask).weaken
      rintro k y (p | ⟨z,hy,p⟩)
      · exact .inl p
      · exact .inr ⟨by omega,hy,p⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.plan (h : Masked b) (pos : 0 < n)
    (plan : Resume.PlanCost e sig P n i (normalized b) R) :
    Resume.PlanCost e sig (Checked e sig P) n i b R := by
  apply (transport plan rfl h).weaken
  rintro _ _ (p | ⟨bad,_⟩)
  · exact p
  · omega

end Kernel.Proofs.Direct.SlotModel.TrapLanding
