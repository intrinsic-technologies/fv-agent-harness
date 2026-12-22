import Kernel.Proofs.ProcessParentHistory
import Kernel.Proofs.UserFaultRolesCut

namespace Kernel.Proofs.Direct.ProcessParent
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.Checked.Execution
open ProcessRun (RoleBytes fieldAddr lm field field_load role_read role_inside RoleStep)
open SlotModel.ProcessRun.Orphan
open SlotModel.FaultDispatch.RolesCut (ScanRole)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {q v i : Fin 16} {x y z : PlatformState} {code : BitVec 32}
  {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat} {P : Check}

theorem visit_other (diff : parent m q ≠ pid m v) (u : Fin 16) :
    parent (visit m v u) q = parent m q := by
  by_cases eq : u = q
  · subst u
    unfold visit
    rw [ite_eq_right diff,ite_self]
  have off (a : Ram) : parent (detach a u) q = parent a q :=
    parent_write (off := 696) a u q 0#32 (by decide) (.inl eq)
  have clear (a : Ram) : parent (free a u) q = parent a q :=
    (off _).trans (parent_write (off := 688) a u q 0#64 (by decide) (.inl eq))
  unfold visit
  split
  · rfl
  split
  · split
    · exact (clear _).trans (off m)
    · exact off m
  · rfl

theorem scan_other (active : state m v ≠ 3) (diff : parent m q ≠ pid m v) (left : Nat) :
    parent (scan v left m) q = parent m q := by
  induction left generalizing m with
  | zero => rfl
  | succ left ih =>
    have hit := visit_other diff (cursor left)
    have keep := visit_identity v (cursor left) active
    have next : parent (visit m v (cursor left)) q ≠ pid (visit m v (cursor left)) v := by
      rw [hit,identity_pid keep]
      exact diff
    exact (ih (fun eq => active ((identity_state keep).symm.trans eq)) next).trans hit

theorem finish_other_parent (m : Ram) (code : BitVec 32) (ne : v ≠ q) :
    parent (finish m v code) q = parent m q := by
  have clear (r : Ram) : parent (free r v) q = parent r q := by
    have off (a : Ram) : parent (detach a v) q = parent a q :=
      parent_write (off := 696) a v q 0#32 (by decide) (.inl ne)
    exact (off _).trans (parent_write (off := 688) r v q 0#64 (by decide) (.inl ne))
  have status := parent_write (off := 720) m v q code (by decide) (.inl ne)
  dsimp only [finish]
  split
  · exact (clear _).trans status
  · rw [parent_write (off := 688) _ v q 3#32 (by decide) (.inl ne)]
    exact status

structure Partial (x y : PlatformState) : Prop where
  parents : ∀ q, parent y.cpu.external q = 0 ∨ parent y.cpu.external q = parent x.cpu.external q
  survives : ∀ i, live lm y i → live lm x i ∧ pid y.cpu.external i = pid x.cpu.external i

theorem Partial.refl (x : PlatformState) : Partial x x :=
  ⟨fun _ => .inr rfl,fun _ h => ⟨h,rfl⟩⟩

theorem Partial.trans (a : Partial x y) (b : Partial y z) : Partial x z := by
  constructor
  · intro q
    rcases b.parents q with zero | same
    · exact .inl zero
    rw [same]
    exact a.parents q
  · intro i h
    obtain ⟨prev,eq⟩ := b.survives i h
    obtain ⟨old,id⟩ := a.survives i prev
    exact ⟨old,eq.trans id⟩

theorem Partial.step (h : ScanRole x y) : Partial x y := by
  constructor
  · intro q
    rcases h with fr | ⟨u,drop | release | zombie⟩
    · exact .inr (parent_frame fr q)
    · rw [parent_frame drop q]
      exact detach_parent _ _ _
    · exact .inr ((parent_frame release q).trans
        (parent_write (off := 688) _ u q 0#64 (by decide) (.inr (.inl (by decide)))))
    · exact .inr ((parent_frame zombie q).trans
        (parent_write (off := 688) _ u q 3#32 (by decide) (.inr (.inl (by decide)))))
  · intro i alive
    refine ⟨h.shrinks i alive,?_⟩
    rcases h with fr | ⟨u,drop | release | zombie⟩
    · exact pid_frame fr i
    · exact (pid_frame drop i).trans (identity_pid (detach_identity _ i u))
    · have ne : u ≠ i := by
        rintro rfl
        exact ProcessRun.free_not_live (RoleStep.release release).2 alive
      exact (pid_frame release i).trans
        (identity_pid (write_identity (off := 688) _ i u 0#64 (by decide) (.inl ne)))
    · have ne : u ≠ i := by
        rintro rfl
        exact (RoleStep.zombie zombie).2 alive
      exact (pid_frame zombie i).trans
        (identity_pid (write_identity (off := 688) _ i u 3#32 (by decide) (.inl ne)))

theorem Partial.of_span (path : Span e sig P k x j y)
    (step : ∀ {t a b o}, P t a b o → ScanRole a b) : Partial x y :=
  path.fold (fun _ a => Partial x a) (.refl x) fun _ _ _ _ pre _ hit =>
    pre.trans (.step (step hit))

theorem Partial.nonzero (h : Partial x y) (ne : parent y.cpu.external q ≠ 0) :
    parent y.cpu.external q = parent x.cpu.external q :=
  (h.parents q).resolve_left ne

theorem Partial.cleared (h : Partial x y) (zero : parent x.cpu.external q = 0) :
    parent y.cpu.external q = 0 :=
  (h.parents q).elim id fun eq => eq.trans zero

end Kernel.Proofs.Direct.ProcessParent
