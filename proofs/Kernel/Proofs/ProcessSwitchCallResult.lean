import Kernel.Proofs.ProcessSwitchRows
import Kernel.Proofs.ProcessSwitchWakeVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l n : Nat} {i : Fin 16} {ip result : Addr} {status : BitVec 32}

def PreservesIssues (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j l : Nat) : Prop :=
  ∀ addr r status, (status = 1 ∨ status = 2) →
    CallsKeep w e sig b i (SavedIssue w e sig b j i addr r status) j l

theorem CallCut.registers (h : CallCut w e sig b j i ip l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : PreservesIssues w e sig b i j l) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Registers s j l ∧ FetchClear (s l) := by
  obtain ⟨m,a,jm,ml,_,park | ready⟩ := h
  · obtain ⟨parked,saved⟩ := park
    have done := saved.blockedComplete parked jm ml cov next (calls _ _ _ (.inr rfl))
    have last := done.registers parked.scan.boot
    exact ⟨last.1,last.2.1⟩
  obtain ⟨r,ans,saved⟩ := ready
  obtain ⟨c,land,clear⟩ := saved.answerComplete ans (Nat.le_of_lt jm) ml cov next
    (calls _ _ _ (.inl rfl))
  have sim := ProcessBoundary.replay (sig := sig) ans.boot
  refine ⟨(land.registers sim next.order).1,?_⟩
  rw [sim.state cov,land.actual]
  exact clear

theorem fromCallCut {v : Fin 16} {k : Nat} {addr : Addr}
    (cut : CallCut w e sig b k v addr l)
    (entry : PhysicalEntry LiveQueueVisits w e sig b k v)
    (ne : i ≠ v) (kind : status = 1 ∨ status = 2)
    (old : SavedIssue w e sig b j i ip result status (traceWith e sig b (k+1))) :
    PeerCut w e sig b (SavedIssue w e sig b j i ip result status) k l :=
  cut.peer ne kind (beforePeer (retainedIssue kind) entry ne old)

end Kernel.Proofs.Direct.ProcessSwitch
