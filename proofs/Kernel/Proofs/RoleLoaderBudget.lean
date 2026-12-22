import Kernel.Proofs.RoleLoaderBudgetHost
import Kernel.Proofs.PortCodecMacHistory
import Kernel.Proofs.HighCopySilentFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold NetRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d : PlatformState} {j n : Nat}

theorem fromQueue (hb : Booted pin w e b)
    (budget : Frame BudgetBytes b.cpu.external d.cpu.external)
    (pos : traceWith e sig b j = x) (cov : CoveredPrefix e sig b j) (le : j ≤ n)
    (plan : Resume.Plan e sig (Assembly.Tick w e sig b) j x (fun l y =>
      Assembly.Slice.AtAdminReport w e sig b l y ∧
      Frame (Registry.nicFixed w) d.cpu.external y.cpu.external))
    (user : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,report,keep⟩ := KeyHandoff.before_user plan.toPrefix pos cov
    (fun step => step.kernel) le user.1
  exact atReport hb report (budget.trans (keep.mono fun _ hp => BudgetBytes.nic hp hb.1)) user

theorem first (hb : Booted pin w e b) (user : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Uncharged e sig b n (traceWith e sig b n) := by
  rcases toFeatures hb user with done | ⟨_,_,_,_,_,_,_,ret,lo,hi,pre,tables,call,le,budget⟩
  · exact done
  obtain ⟨cov,atK,_⟩ := pre.ticks.traced (b₀ := b) rfl covered_zero
  have plan := call.commandsFixed hb pre tables
  obtain ⟨j,x,path,bound,out⟩ := KeyHandoff.before_user plan.toPrefix atK cov
    (fun step => (Assembly.Tick.nicRead (b := b) step.1).kernel) le user.1
  obtain ⟨covered,state,_⟩ := path.traced atK cov
  rcases out with ⟨failed,fr,_⟩ | ⟨_,y,_,cursor,post,steps,bp,fr⟩
  · have kept := budget.trans (fr.mono fun _ hp => BudgetBytes.nic hp hb.1)
    exact fromQueue (d := x) hb kept state covered bound (failedFixed hb ret lo hi failed) user
  · have kept := budget.trans (fr.mono fun _ hp => BudgetBytes.nic hp hb.1)
    exact fromQueue (d := y) hb kept state covered bound
      (reportAfterRssFixed hb ret lo hi cursor post steps bp) user

end Kernel.Proofs.Direct.RoleLoader.Budget
