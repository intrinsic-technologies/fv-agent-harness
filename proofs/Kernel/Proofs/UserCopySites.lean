import Kernel.Proofs.AssemblyTracePlan
import Kernel.Proofs.UserCopyBoundary

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def WithBoundary (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (P : Check) : Check :=
  fun k a c o => P k a c o ∧ Boundary e sig b k

def WithSite (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) (P : Check) : Check :=
  fun k a c o => P k a c o ∧ a.cpu.RIP ≠ KernelLinkMap.pinned.blockedRetryPc ∧ Site e sig k a i

variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {P : Check} {k n : Nat} {i : Fin 16} {R : Resume.Post}

theorem onTraceKeep (path : Resume.PlanCost e sig (WithSite e sig i P) n k x R)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (active : Active (traceWith e sig b) i k)
    (priv : ∀ {t a c o}, P t a c o → a.cpu.CPL = 0) :
    Resume.PlanCost e sig (WithBoundary e sig b P) n k x (fun l y =>
      Active (traceWith e sig b) i l ∧ R l y) := by
  refine (path.onTrace (H := fun j _ => Active (traceWith e sig b) i j) actual cov active
    (Q := WithBoundary e sig b P) ?_).weaken (fun out => ⟨out.2.2.2,out.1⟩)
  rintro j a c o _ ⟨step,away,site⟩ eq _ prev
  subst a
  exact ⟨⟨step,Boundary.ofSite rfl site prev⟩,prev.next (priv step) away⟩

theorem onTrace (path : Resume.PlanCost e sig (WithSite e sig i P) n k x R)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (active : Active (traceWith e sig b) i k)
    (priv : ∀ {t a c o}, P t a c o → a.cpu.CPL = 0) :
    Resume.PlanCost e sig (WithBoundary e sig b P) n k x R :=
  (onTraceKeep path actual cov active priv).weaken fun out => out.2

theorem offTrace (path : Resume.PlanCost e sig P n k x R)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (other : ∀ {t a c o}, P t a c o → NoEntry a.cpu.RIP) :
    Resume.PlanCost e sig (WithBoundary e sig b P) n k x R := by
  refine (path.onTrace (H := fun _ _ => True) actual cov trivial
    (Q := WithBoundary e sig b P) ?_).weaken (fun out => out.1)
  exact fun _ step eq _ _ => ⟨⟨step,Boundary.other eq (other step)⟩,trivial⟩

end Kernel.Proofs.Direct.CopyGuard
