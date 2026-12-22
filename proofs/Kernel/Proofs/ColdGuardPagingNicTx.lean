import Kernel.Proofs.RunMacAdmin
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions MacLog
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b : PlatformState} {i j : Nat}

theorem Fresh.noDoorbell (h : Fresh w e sig model j) (lt : i < j) :
    EgressRun.QuietTx i (traceWith e sig model i) (traceWith e sig model (i+1))
      (obsWith e sig model i) := by
  apply List.filter_eq_nil_iff.mpr
  intro ev mem yes
  have done := (h.checked i lt).guard
    (.inl (.inr (.inr (.inr (.inl ⟨ev,mem,.inl (beq_iff_eq.mp yes)⟩)))))
  apply h.unused 0
  apply h.hist.seen_iff.mpr
  obtain ⟨t,early,write⟩ := List.mem_flatMap.mp (done 0).mem
  exact ⟨MacLog.byte w 0,List.mem_flatMap.mpr ⟨t,List.mem_range.mpr
    (Nat.lt_trans (List.mem_range.mp early) lt),write⟩⟩

theorem Cursor.beforeTx (cur : Cursor w e sig model j b) (hb : Booted pin w e model) :
    EgressRun.BeforeTx e sig model j b := by
  suffices ∀ i ≤ j, EgressRun.BeforeTx e sig model i (traceWith e sig model i) by
    rw [← cur.state]
    exact this j (Nat.le_refl _)
  intro i le
  induction i with
  | zero => exact .boot hb sig
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le le)
    exact (prev.edge hb (cur.fresh.checked k le).success (cur.fresh.noDoorbell le)).2

end Kernel.Proofs.Direct.RunMac
