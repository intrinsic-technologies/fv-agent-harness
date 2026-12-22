import Kernel.Proofs.SysTransitionBlocked
import Kernel.Proofs.SysTransitionRetryGuarded
import Kernel.Proofs.SlotModelRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (active_slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : TraceStates} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l t : Nat} {b a c : PlatformState} {sp : Addr} {x : View}

theorem Waiting.retryNext (h : Waiting s j k) (origin : Transport.original lm s k 0)
    (roles : Frame RoleBytes (s k).cpu.external (s (k+1)).cpu.external)
    (tf : Frame (SavedFrame 0) (s k).cpu.external (s (k+1)).cpu.external)
    (priv : (s (k+1)).cpu.CPL = 0) :
    Waiting s j (k+1) ∧ Transport.original lm s (k+1) 0 := by
  have now : field (s (k+1)) 0 lm.procStateOff = 2 :=
    Eq.trans (role_eq roles 0 (off := 688) (by decide) (by decide)) h.state
  refine ⟨h.later (Nat.le_succ _) ?_ now tf,
    extend_boot origin (.inr now) (same_fields fun _ lo hi => role_eq roles 0 (by omega) hi)⟩
  intro q lo hi user
  have : q = k+1 := by omega
  subst q
  rw [priv] at user
  contradiction

theorem RetryStep.waiting (path : Span e sig (RetryStep w e sig) k a l c)
    (cov : CoveredPrefix e sig b k) (eq : traceWith e sig b k = a)
    (h : Waiting (traceWith e sig b) j k) (roles : Roles (traceWith e sig b) k) :
    Waiting (traceWith e sig b) j l ∧ Transport.original lm (traceWith e sig b) l 0 := by
  let inv := fun q z => CoveredPrefix e sig b q ∧ traceWith e sig b q = z ∧
    Waiting (traceWith e sig b) j q ∧ Transport.original lm (traceWith e sig b) q 0
  suffices inv l c from this.2.2
  apply path.fold inv ⟨cov,eq,h,(roles.boot 0 (.inr h.state) (by decide)).1⟩
  rintro q u v obs ⟨old,atU,wait,orig⟩ edge step
  obtain ⟨next,atV,_⟩ := edge.actual atU old
  refine ⟨next,atV,wait.retryNext orig ?_ ?_ ?_⟩
  · rw [atU,atV]
    exact (RetryStep.guards step).mono fun _ hp => .inr hp
  · rw [atU,atV]; exact RetryStep.tf step 0
  · rw [atV]; exact (RetryStep.checked step).priv.2

theorem RetryStep.blocked (path : Span e sig (RetryStep w e sig) k a l c)
    (cov : CoveredPrefix e sig b k) (eq : traceWith e sig b k = a)
    (h : Transport.blockedRetry lm pin (traceWith e sig b) k) :
    Transport.blockedRetry lm pin (traceWith e sig b) l := by
  let inv := fun q z => CoveredPrefix e sig b q ∧ traceWith e sig b q = z ∧
    Transport.blockedRetry lm pin (traceWith e sig b) q
  suffices inv l c from this.2.2
  apply path.fold inv ⟨cov,eq,h⟩
  rintro q u v obs ⟨old,atU,hit⟩ edge step
  obtain ⟨next,atV,_⟩ := edge.actual atU old
  refine ⟨next,atV,blockedNext hit ?_ ?_ ?_ ?_⟩
  · rw [atU,atV]
    exact (RetryStep.guards step).mono fun _ hp => .inr hp
  · rw [atU,atV]; exact RetryStep.tf step 0
  · rw [atU,atV]; exact (RetryStep.checked step).root
  · rw [atV]; exact (RetryStep.checked step).priv.2

end Kernel.Proofs.Direct.SlotModel.SysTransition
