import Kernel.Proofs.ProcessRunOrphans
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {b c : PlatformState} {i t u : Fin 16} {m : Ram} {code : BitVec 32}

theorem visit_used (m : Ram) (i t u : Fin 16) :
    (state (visit m i u) t = 0 ∧ parent (visit m i u) t = 0) ∨
      Frame (identity t) m (visit m i u) := by
  unfold visit
  split
  · exact .inr (.refl _)
  split
  · split
    · by_cases eq : u = t
      · subst u
        exact .inl ⟨free_state _ _,read_back _ _ _ (by decide) (by decide)⟩
      · exact .inr ((detach_identity m t u).trans (free_identity _ eq))
    · exact .inr (detach_identity m t u)
  · exact .inr (.refl _)

theorem finish_other (m : Ram) (code : BitVec 32) (ne : i ≠ t) :
    Frame (identity t) m (finish m i code) := by
  dsimp only [finish]
  refine (write_identity (off := 720) m t i code (by decide) (.inl ne)).trans ?_
  split
  · exact free_identity _ ne
  · exact write_identity _ _ _ _ (by decide) (.inl ne)

theorem parent_write {off n : Nat} (m : Ram) (u t : Fin 16) (v : BitVec n)
    (bound : off + n/8 ≤ 912) (apart : u ≠ t ∨ off + n/8 ≤ 696 ∨ 700 ≤ off) :
    parent (memStore m (fieldAddr u off) v) t = parent m t := by
  apply read_past
  unfold Separate
  rw [field_nat u (by omega),field_nat t (by decide)]
  omega

theorem detach_parent (m : Ram) (u t : Fin 16) :
    parent (detach m u) t = 0 ∨ parent (detach m u) t = parent m t := by
  by_cases same : u = t
  · subst u; exact .inl (read_back _ _ _ (by decide) (by decide))
  exact .inr (parent_write (off := 696) m u t 0#32 (by decide) (.inl same))

theorem free_parent (m : Ram) (u t : Fin 16) :
    parent (free m u) t = 0 ∨ parent (free m u) t = parent m t := by
  have step := detach_parent (memStore m (fieldAddr u 688) 0#64) u t
  exact step.imp_right fun h => h.trans (parent_write (off := 688) m u t 0#64
    (by decide) (.inr (.inl (by decide))))

theorem visit_parent (m : Ram) (i t u : Fin 16) :
    parent (visit m i u) t = 0 ∨ parent (visit m i u) t = parent m t := by
  unfold visit
  split
  · exact .inr rfl
  split
  · split
    · rcases free_parent (detach m u) u t with zero | same
      · exact .inl zero
      rw [same]
      exact detach_parent _ _ _
    · exact detach_parent _ _ _
  · exact .inr rfl

theorem scan_parent (m : Ram) (i t : Fin 16) (left : Nat) :
    parent (scan i left m) t = 0 ∨ parent (scan i left m) t = parent m t := by
  induction left generalizing m with
  | zero => exact .inr rfl
  | succ left ih =>
    rcases ih (visit m i (cursor left)) with zero | same
    · exact .inl zero
    rw [scan,same]
    exact visit_parent _ _ _ _

theorem result_parent (m : Ram) (i t : Fin 16) (code : BitVec 32) :
    parent (result m i code) t = 0 ∨ parent (result m i code) t = parent m t := by
  have eq := parent_write (off := 720) (scan i 16 m) i t code (by decide) (.inr (.inr (by decide)))
  dsimp only [result,finish]
  split
  · rcases free_parent (memStore (scan i 16 m) (fieldAddr i 720) code) i t with zero | same
    · exact .inl zero
    rw [same,eq]
    exact scan_parent _ _ _ _
  · rw [parent_write (off := 688) _ i t 3#32 (by decide) (.inr (.inl (by decide))),eq]
    exact scan_parent _ _ _ _

theorem scan_used (m : Ram) (i t : Fin 16) (left : Nat) :
    (state (scan i left m) t = 0 ∧ parent (scan i left m) t = 0) ∨
      Frame (identity t) m (scan i left m) := by
  induction left generalizing m with
  | zero => exact .inr (.refl _)
  | succ left ih =>
    rw [scan]
    rcases ih (visit m i (cursor left)) with cleared | same
    · exact .inl cleared
    rcases visit_used m i t (cursor left) with gone | kept
    · refine .inl ⟨(identity_state same).trans gone.1,?_⟩
      exact (scan_parent (visit m i (cursor left)) i t left).elim id (fun eq => eq.trans gone.2)
    · exact .inr (kept.trans same)

theorem zombie_pid (code : BitVec 32) (hasParent : parent m i ≠ 0) :
    pid (finish m i code) i = pid m i := by
  dsimp only [finish]
  rw [finish_parent,ite_eq_right hasParent]
  have keep := write_identity (off := 720) m i i code (by decide) (.inr (by decide))
  refine Eq.trans ?_ (identity_pid keep)
  apply read_past
  unfold Separate
  rw [field_nat i (by decide),field_nat i (by decide)]
  omega

theorem result_used (victim : state m i ≠ 0) (used : state (result m i code) t ≠ 0) :
    state m t ≠ 0 ∧ pid (result m i code) t = pid m t ∧
      (state (result m i code) t = state m t ∨ state (result m i code) t = 3) := by
  by_cases eq : i = t
  · subst t
    have hasParent : parent (scan i 16 m) i ≠ 0 := by
      intro no
      exact used ((result_state m i code).trans (ite_eq_left no))
    rcases scan_used m i i 16 with gone | same
    · exact (hasParent gone.2).elim
    exact ⟨victim,(zombie_pid code hasParent).trans (identity_pid same),
      .inr ((result_state m i code).trans (ite_eq_right hasParent))⟩
  have post := finish_other (scan i 16 m) code eq
  rcases scan_used m i t 16 with gone | same
  · exact (used ((identity_state post).trans gone.1)).elim
  have fr := same.trans post
  exact ⟨fun zero => used ((identity_state fr).trans zero),identity_pid fr,.inl (identity_state fr)⟩

theorem active_state {v : BitVec 32} (h : v = 1 ∨ v = 2) : v ≠ 0 ∧ v ≠ 3 := by
  rcases h with rfl | rfl <;> decide

theorem result_live (m : Ram) (i t : Fin 16) (code : BitVec 32) :
    (state (result m i code) t = 1 ∨ state (result m i code) t = 2) ↔
      t ≠ i ∧ (state m t = 1 ∨ state m t = 2) := by
  by_cases eq : i = t
  · subst t
    rw [result_state]
    split <;> simp
  unfold result
  rw [identity_state (finish_other (scan i 16 m) code eq),and_iff_right (Ne.symm eq)]
  rcases scan_used m i t 16 with gone | same
  · have dead : ¬ (state m t = 1 ∨ state m t = 2) := by
      intro live
      have kept := identity_state (scan_identity i 16 (active_state live).2)
      exact (active_state live).1 (kept.symm.trans gone.1)
    rw [gone.1]
    exact iff_of_false (by decide) dead
  · rw [identity_state same]

theorem frame_live (fr : Frame RoleBytes m c.cpu.external) (t : Fin 16) :
    live lm c t ↔ state m t = 1 ∨ state m t = 2 := by
  have eq : (field c t lm.procStateOff).toBitVec = state m t :=
    role_read fr t (by decide) (by decide)
  rw [← eq]
  exact or_congr UInt32.toBitVec_inj.symm UInt32.toBitVec_inj.symm

theorem survivors (fr : Frame RoleBytes (result b.cpu.external i code) c.cpu.external)
    (t : Fin 16) : live lm c t ↔ t ≠ i ∧ live lm b t := by
  rw [frame_live fr t,result_live]
  exact and_congr_right fun _ => (frame_live (c := b) (.refl _) t).symm

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
