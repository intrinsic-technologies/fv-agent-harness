import Kernel.Proofs.ProcessLaunchInitial
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessSwitchClear

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def FreshVisits : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {k t : Nat} {i : Fin 16} {ip sp : Addr},
    Booted pin w e b →
    Kernel.Proofs.Checked.FirstUser (Checked.Execution.traceWith e sig b) k →
    Checked.Execution.CoveredPrefix e sig b t →
    ProcessView.FirstVisit (Checked.Execution.traceWith e sig b) i t → i.val < 3 → i.val ≠ 0 →
    ProcessSwitch.WaitingFresh i ip sp (Checked.Execution.traceWith e sig b k)
      (Checked.Execution.traceWith e sig b k) →
    ip.toNat < 2^47 → sp.toNat < 2^47 →
    ProcessSwitch.FreshReturn i ip sp (Checked.Execution.traceWith e sig b t) ∧
    ProcessSwitch.FreshFlags (Checked.Execution.traceWith e sig b t) ∧
    ProcessView.Unchanged i (Checked.Execution.traceWith e sig b k)
      (Checked.Execution.traceWith e sig b t) ∧
    ProcessSwitch.FetchClear (Checked.Execution.traceWith e sig b t)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem unchanged_refl (i : Fin 16) (x : PlatformState) : ProcessView.Unchanged i x x :=
  ⟨fun _ _ => rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem initial (visits : FreshVisits) (boot : Booted pin w e b)
    (first : FirstUser (traceWith e sig b) k) (cov : CoveredPrefix e sig b (k+n)) :
    ∀ i : ProcessView.Slot, i.val < 3 → ∀ t ≤ k+n, ProcessView.FirstVisit (traceWith e sig b) i t →
      ProcessView.Fresh (traceWith e sig b t)
        (BitVec.ofNat 64 (Elf.elfEntry (ProcessView.image w i))) 0x103feffc0 ∧
      ProcessView.Unchanged i (traceWith e sig b k) (traceWith e sig b t) := by
  intro i small t le vis
  have sim := ProcessBoundary.replay (sig := sig) boot
  have same : ∀ r ≤ k+n, traceWith e sig b r = Checked.Execution.traceWith e sig b r :=
    fun _ h => sim.state (cov.mono h)
  obtain ⟨cfirst,_,_⟩ := chosen boot first
  have kn : k ≤ k+n := Nat.le_add_right k n
  have cvis : ProcessView.FirstVisit (Checked.Execution.traceWith e sig b) i t := by
    obtain ⟨⟨cpl,act⟩,before⟩ := vis
    refine ⟨⟨?_,?_⟩,fun r lt hit => before r lt ?_⟩
    · rw [← same t le]; exact cpl
    · unfold Transport.active; rw [← same t le]; exact act
    · obtain ⟨cpl',act'⟩ := hit
      refine ⟨?_,?_⟩
      · rw [same r (by omega)]; exact cpl'
      · unfold Transport.active; rw [same r (by omega)]; exact act'
  have tk : k ≤ t := Nat.le_of_not_lt fun lt => cfirst.2 t lt cvis.1.1
  rw [same t le,same k kn]
  by_cases zero : i.val = 0
  · have i0 : i = 0 := Fin.ext zero
    subst i0
    have tEq : t = k := by
      apply Nat.le_antisymm _ tk
      apply Nat.le_of_not_lt
      intro gt
      apply cvis.2 k gt
      have u := firstUser boot first
      refine ⟨?_,?_⟩
      · rw [← same k kn]; exact u.1
      · unfold Transport.active; rw [← same k kn]; exact u.2
    subst tEq
    exact ⟨firstFresh boot cfirst,unchanged_refl 0 _⟩
  · obtain ⟨r,hr⟩ : ∃ r : RoleLoader.Role, r.slot = i := by
      have cases : i.val = 1 ∨ i.val = 2 := by omega
      rcases cases with h | h
      · exact ⟨.tools,Fin.ext h.symm⟩
      · exact ⟨.core,Fin.ext h.symm⟩
    subst hr
    have wait := firstWaiting boot cfirst r zero
    obtain ⟨ret,flags,same',_⟩ := visits boot cfirst (sim.covered.mp (cov.mono le)) cvis small zero wait
      (RoleLoader.Role.entryLow r boot.1) (by decide)
    rw [image_role]
    exact ⟨freshOf ret flags,same'⟩

theorem firstVisitClear (visits : FreshVisits) (boot : Booted pin w e b)
    (first : FirstUser (traceWith e sig b) k) (cov : CoveredPrefix e sig b (k+n))
    (i : ProcessView.Slot) (small : i.val < 3) (t : Nat) (le : t ≤ k+n)
    (vis : ProcessView.FirstVisit (traceWith e sig b) i t) :
    ProcessSwitch.FetchClear (traceWith e sig b t) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have same : ∀ r ≤ k+n, traceWith e sig b r = Checked.Execution.traceWith e sig b r :=
    fun _ h => sim.state (cov.mono h)
  obtain ⟨cfirst,_,_⟩ := chosen boot first
  have kn : k ≤ k+n := Nat.le_add_right k n
  have cvis : ProcessView.FirstVisit (Checked.Execution.traceWith e sig b) i t := by
    obtain ⟨⟨cpl,act⟩,before⟩ := vis
    refine ⟨⟨?_,?_⟩,fun r lt hit => before r lt ?_⟩
    · rw [← same t le]; exact cpl
    · unfold Transport.active; rw [← same t le]; exact act
    · obtain ⟨cpl',act'⟩ := hit
      refine ⟨?_,?_⟩
      · rw [same r (by omega)]; exact cpl'
      · unfold Transport.active; rw [same r (by omega)]; exact act'
  have tk : k ≤ t := Nat.le_of_not_lt fun lt => cfirst.2 t lt cvis.1.1
  rw [same t le]
  by_cases zero : i.val = 0
  · have i0 : i = 0 := Fin.ext zero
    subst i0
    have tEq : t = k := by
      apply Nat.le_antisymm _ tk
      apply Nat.le_of_not_lt
      intro gt
      apply cvis.2 k gt
      have u := firstUser boot first
      refine ⟨?_,?_⟩
      · rw [← same k kn]; exact u.1
      · unfold Transport.active; rw [← same k kn]; exact u.2
    subst tEq
    obtain ⟨_,_,_,trace⟩ := firstTrace boot cfirst
    exact ProcessSwitch.bootClear trace.result
  · obtain ⟨r,hr⟩ : ∃ r : RoleLoader.Role, r.slot = i := by
      have cases : i.val = 1 ∨ i.val = 2 := by omega
      rcases cases with h | h
      · exact ⟨.tools,Fin.ext h.symm⟩
      · exact ⟨.core,Fin.ext h.symm⟩
    subst hr
    exact (visits boot cfirst (sim.covered.mp (cov.mono le)) cvis small zero
      (firstWaiting boot cfirst r zero) (RoleLoader.Role.entryLow r boot.1) (by decide)).2.2.2

end Kernel.Proofs.Direct.ProcessLaunch
