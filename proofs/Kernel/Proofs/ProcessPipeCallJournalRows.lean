import Kernel.Proofs.ProcessPipeCallJournal
import Kernel.Proofs.ProcessRingsLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Kernel.Proofs.Direct.ProcessRings
open Kernel.Proofs.Direct.SlotModel.SysTransition (RowsAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Observed (s : TraceStates) (k n : Nat) : Prop where
  journal : Rings.Journal s k n
  ticks : ∀ d < n, Ticks s k d
  inv : ∀ d ≤ n, ∀ p, Inv s k d p

theorem observedOfRows {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k n : Nat} {d : Definitions.Destination}
    (conf : Definitions.ConfinementGuarantee pin d)
    (boot : Booted pin w e b) (sim : Refinement.Match e sig b)
    (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b (k+n)) (rows : ∀ m < n, RowsAt e sig b (k+m)) :
    Observed (traceWith e sig b) k n := by
  have all : ∀ m < n, Ticks (traceWith e sig b) k m := by
    intro u hu
    by_cases user : (traceWith e sig b (k+u)).cpu.CPL = 3
    · exact user_ticks conf boot (cov.mono (by omega)) user
    refine ticks_of_edges_before (n := n)
      (Consume := fun t p => ∃ v, Consume v e sig b t p) ?_ ?_ ?_ u hu user
    · intro m lt kernel
      have eq : ∀ i ≤ k+m+1, traceWith e sig b i = Kernel.Proofs.Checked.Execution.traceWith e sig b i :=
        fun _ le => sim.state (cov.mono (by omega))
      have user : (Checked.Execution.traceWith e sig b k).cpu.CPL = 3 := by
        rw [← eq k (by omega)]
        exact first.1
      exact replayEdge eq ((rows m lt).edge k m rfl user (by rw [← eq (k+m) (by omega)]; exact kernel))
    · intro m lt p _ _ ctx
      exact (replayConsume sim first cov lt ctx).1
    · intro m lt p ctx
      exact (replayConsume sim first cov lt ctx).2
  have start := start_words conf boot first (cov.mono (Nat.le_add_right k n))
  have history := journal_of_ticks (fun p => (start p).1) (fun p => (start p).2)
  exact ⟨(history n all).1,all,fun m le =>
    (history m (fun d h => all d (Nat.lt_of_lt_of_le h le))).2⟩

end Kernel.Proofs.Direct.ProcessPipeCall
