import Kernel.Proofs.ProcessPipeCallConsume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRings (Advance Lower Quiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {j k n t u N : Nat} {b : PlatformState} {o : StepObs} {p : ProcessView.Rings.Pipe}

theorem observedWindow (cov : CoveredPrefix e sig b N)
    (eq : ∀ i ≤ N, s i = traceWith e sig b i) (stop : t ≤ N)
    (pc : (traceWith e sig b j).cpu.RIP = 0x202660)
    (free : (traceWith e sig b j).cpu.Event_Blocked.NMI_BLOCKED = false)
    (path : Span e sig (SlotModel.Trap.Interruption w e sig)
      j (traceWith e sig b j) t (traceWith e sig b t)) :
    (∀ i, j ≤ i → i ≤ t → AwayFromRing (s i)) ∧
      (∀ i, j ≤ i → i < t → (s i).cpu.CPL = 0 ∧ ∀ p, Quiet s i p) := by
  have start := pauseLe path
  have pre : CoveredPrefix e sig b j := fun i hi => cov i (by omega)
  have windows := pauseWindow rfl pre pc free path
  constructor
  · intro i lo hi
    rw [eq i (by omega)]
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (windows.2.2 i lo lt).1
    exact windows.2.1
  intro i lo hi
  have irq := (path.traced rfl pre).2.2 i lo hi
  rw [← eq i (by omega),← eq (i+1) (by omega)] at irq
  exact ⟨irq.priv.1,pauseQuiet irq⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem countChanged (adv : Advance s j p n) (lo : j < t)
    (path : ∀ i, j < i → i < t → Quiet s i p)
    (dec : Lower s t p n) : ¬ Quiet s t p := by
  have still : ∀ u, j < u → u ≤ t → ProcessView.Rings.count s u p =
      ProcessView.Rings.count s j p := by
    intro u
    induction u with
    | zero => omega
    | succ u ih =>
      intro l h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt | rfl
      · exact (path u lt (by omega)).cnt.trans (ih lt (by omega))
      exact adv.cnt
  intro quiet
  have same := still t lo (Nat.le_refl _)
  have := adv.le
  have := adv.pos
  have := dec.cnt
  have := quiet.cnt
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
