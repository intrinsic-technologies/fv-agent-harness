import Kernel.Proofs.ProcessFilePoolVisitsSpec
import Kernel.Proofs.ProcessFilesStable

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {i j l h t fd : Nat} {o : Files.Description} {u : Files.Inode}

theorem Holds.trans (a : Holds s t i fd o u) (b : Holds s i j fd o u) (ti : t ≤ i) :
    Holds s t j fd o u := by
  intro l left right
  rcases Nat.le_total l i with early | late
  · exact a l left early
  obtain ⟨file,gen⟩ := b l late right
  exact ⟨file,gen.trans (a i ti (Nat.le_refl i)).2⟩

theorem Keeps.trans (a : Keeps s t i) (b : Keeps s i j) (ti : t ≤ i) :
    Keeps s t j := by
  intro fd o u held
  have pre := a held
  exact pre.trans (b (pre i ti (Nat.le_refl i)).1) ti

theorem keepsOfFrames
    (frames : ∀ l, i ≤ l → l < j →
      Direct.Frame ProcessFiles.FileKeep (s l).cpu.external (s (l+1)).cpu.external) :
    Keeps s i j := by
  intro fd o u file l lo hi
  induction lo with
  | refl => exact ⟨file,rfl⟩
  | @step l lt ih =>
    have prev := ih (by omega)
    obtain ⟨next,gen⟩ := ProcessFiles.FileKeep.transfer (y := s (l+1))
      (frames l lt hi) prev.1
    exact ⟨next,gen.trans prev.2⟩

private theorem previous (s : TraceStates) (lt : t < l) :
    ∃ i, t ≤ i ∧ i < l ∧ (i = t ∨ (s i).cpu.CPL = 3) ∧
      ∀ m, i < m → m < l → (s m).cpu.CPL ≠ 3 := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases last : l = t ∨ (s l).cpu.CPL = 3
    · exact ⟨l,by omega,by omega,last,fun m lo hi => False.elim (by omega)⟩
    obtain ⟨i,lo,hi,start,away⟩ := ih (by omega)
    refine ⟨i,lo,by omega,start,?_⟩
    intro m left right
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ right) with rfl | before
    · exact fun user => last (.inr user)
    · exact away _ left before

private theorem allIntervals (before : t < j) (user : (s j).cpu.CPL = 3)
    (live : ∀ l, t ≤ l → l ≤ j → Transport.live link (s l) 1)
    (first : ∀ l, l ≤ j → Interval s t l → Keeps s t l)
    (later : ∀ i l, t ≤ i → l ≤ j → Interval s i l → (s i).cpu.CPL = 3 → Keeps s i l) :
    Keeps s t j := by
  intro fd o u held
  suffices ∀ l, t < l → l ≤ j → (s l).cpu.CPL = 3 → Holds s t l fd o u from
    this j before (Nat.le_refl _) user
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro tl lj current
    obtain ⟨i,lo,hi,start,quiet⟩ := previous s tl
    have part : Interval s i l := ⟨hi,current,quiet,fun m left right =>
      live m (by omega) (by omega)⟩
    by_cases eq : i = t
    · subst i
      exact first l lj part held
    have ring := start.resolve_left eq
    have prior := ih i hi (by omega) (by omega) ring
    exact prior.trans (later i l lo lj part ring (prior i lo (Nat.le_refl _)).1) lo

variable [Kernel.Proofs.NetworkConfig]

theorem openAtCuts (reply : OpenReply) (visits : Visits) : OpenAtCuts := by
  unfold OpenAtCuts
  dsimp only
  intro w e sig b h t j boot covered before call num applied ok user _pid retained
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have src := (ProcessBoundary.visit boot covered user).2
  have original := (src.user.system.roles.boot 1 (.inl src.user.runnable) (by decide)).1
  obtain ⟨_,k,_,first,history⟩ := original
  have lower : k ≤ h := by
    apply Nat.le_of_not_lt
    intro early
    apply first.2 h early
    rw [← sim.state (covered.mono (Nat.le_of_lt (Nat.lt_trans applied.order before)))]
    exact call.1
  have order := applied.order
  have live : ∀ l, t ≤ l → l ≤ j → Transport.live link (traceWith e sig b l) 1 := by
    intro l lo hi
    rw [sim.state (covered.mono hi)]
    exact (history l (by omega) hi).1
  intro o u file
  exact allIntervals before user.1 live
    (fun _ hi part => reply boot (covered.mono hi) part call num applied ok)
    (fun i _ lo hi part ring => visits boot (covered.mono hi) part ring
      (retained i lo (Nat.lt_of_lt_of_le part.order hi))) file

end Kernel.Proofs.Direct.ProcessFilePool
