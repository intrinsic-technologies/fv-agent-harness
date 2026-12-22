import Kernel.Proofs.ProcessFilesEntry
import Kernel.Proofs.PrefixPlanBasic
import Kernel.Spec.Guarantees.ProcessView.Files

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open ProcessView.Files (Applied)
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {s : TraceStates} {j l t : Nat} {P : Check} {R : Resume.Post}

theorem unique {u : Nat} (a : Applied s j t) (c : Applied s j u) : t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · exact (c.first _ a.order lt a.pc).elim
  · exact eq
  · exact (a.first _ c.order gt c.pc).elim

def Prior (P : Check) : Check :=
  fun k x y o => P k x y o ∧ x.cpu.CPL = 0 ∧ x.cpu.RIP ≠ 0x200cae

theorem atResult (covered : CoveredPrefix e sig b (j+1))
    (plan : Resume.PrefixPlan e sig (Prior P) (j+1) (traceWith e sig b (j+1)) R)
    (result : ∀ t x, R t x → x.cpu.CPL = 0 ∧ x.cpu.RIP = 0x200cae)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ R t (traceWith e sig b t) := by
  have bound {t : Nat} {x : PlatformState}
      (span : Span e sig (Prior P) (j+1) (traceWith e sig b (j+1)) t x) : t ≤ l := by
    apply Nat.le_of_not_gt
    intro gt
    have status := ((span.traced rfl covered).2.2 l lt gt).2
    rcases seen with user | answer
    · have bad := status.1.symm.trans user
      contradiction
    · exact status.2 answer
  rcases plan (l+1) (by omega) with ⟨t,x,span,_,done⟩ | ⟨x,span⟩
  · have order : j < t := span.fold (fun u _ => j < u) (by omega)
      (fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h)
    obtain ⟨_,atT,ticks⟩ := span.traced rfl covered
    subst x
    obtain ⟨priv,pc⟩ := result t _ done
    refine ⟨t,bound span,⟨order,?_,pc,?_⟩,done⟩
    · intro u lo hi
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact (ticks u lo h).2.1
      · exact priv
    · exact fun u lo hi => (ticks u lo hi).2.2
  · exact (Nat.not_succ_le_self _ (bound span)).elim

end Kernel.Proofs.Direct.ProcessFiles
