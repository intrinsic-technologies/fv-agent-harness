import Kernel.Proofs.DmaRunDual
import Kernel.Proofs.DmaRunUnused
import Kernel.Proofs.EgressRunDebtCpu
import Kernel.Proofs.DmaRunDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
open RunService (UserBoundary Scheduled Unused Managed CheckedAcq AcqSafe Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16} {t : BusCpu} {up : Bool}

theorem userScheduled (s : UserBoundary w e sig b k x) : Scheduled e sig b k x := by
  cases s with
  | unused a => exact a.toScheduled
  | between a => exact a.toScheduled
  | teardown a _ => exact a.toScheduled

theorem Dual.acqChecks {K : Check} {j : Nat} {y : PlatformState}
    (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y)
    (check : ∀ {l u v obs}, K l u v obs →
      AcqSafe e sig l u v obs ∧ Preserves e sig l u v obs ∧ obs.mmioWrites = []) :
    Span e sig (CheckedAcq e sig) k x j y := by
  cases up
  · change Unused e sig b k x at a
    have out := path.fold (fun l u => Unused e sig b l u ∧
        Span e sig (CheckedAcq e sig) k x l u) ⟨a,.zero _ _⟩ (by
      rintro _ _ _ _ ⟨prev,steps⟩ edge h
      obtain ⟨frame,_,quiet⟩ := check h
      exact ⟨prev.edge hb edge quiet,steps.snoc edge ⟨frame,prev.stepTargets edge quiet⟩⟩)
    exact out.2
  · change Managed e sig b 0 k x at a
    obtain ⟨_,rx⟩ := a.toResident.receiver
    exact rx.acqChecks path fun h => ⟨(check h).1,(check h).2.1⟩

theorem retiredDevice (hb : Booted pin w e b) (s : UserBoundary w e sig b k x)
    (src : UserRun.Source i x) (ret : UserRun.Retired w e sig k x i t) :
    DeviceRule w e sig b k (raiseSignal (sig k) x) := by
  have scheduled := userScheduled s
  have eq := scheduled.actual
  subst x
  exact device_at hb scheduled.raised src.mappings s.facts.1 s.facts.2.1 s.facts.2.2 ret.step ret.writes.nic

end Kernel.Proofs.Direct.DmaRun
