import Kernel.Proofs.NicAdminMacUser
import Kernel.Proofs.RunMacCuts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n : Nat} {i : Fin 16}

theorem Record.fresh (pre : RunMac.Fresh w e sig b n) (hb : Booted pin w e b)
    (lt : k < n) : Record w e sig b k :=
  .checked hb.1 (pre.historyAt hb (Nat.le_of_lt lt)) (pre.checked k lt)

theorem Continuing.through {K : Check} (pre : Continuing w e sig b k)
    (hw : valid w) (hist : MacLog.At w e sig b k)
    (cov : CoveredPrefix e sig b k) (state : traceWith e sig b k = a)
    {c : PlatformState} (path : Span e sig K k a n c)
    (quiet : ∀ {l x y o}, K l x y o →
      RunMac.BeforeStore e (raiseSignal (sig l) x) ∧ o.mmioWrites = []) :
    Continuing w e sig b n ∧ MacLog.At w e sig b n ∧
      ∀ l, k ≤ l → l < n → Checks w e sig b l := by
  refine (path.fold (fun l x => CoveredPrefix e sig b l ∧ traceWith e sig b l = x ∧
    Continuing w e sig b l ∧ MacLog.At w e sig b l ∧ ∀ j, k ≤ j → j < l → Checks w e sig b j)
    ⟨cov,state,pre,hist,by intros; omega⟩ ?_).2.2
  rintro l x y o ⟨covered,atL,mode,old,checks⟩ edge h
  obtain ⟨extended,post,obs⟩ := edge.actual atL covered
  obtain ⟨cpu,mmio⟩ := quiet h
  subst x
  obtain ⟨step,next⟩ := mode.kernel hw old cpu (by rw [obs]; exact mmio)
  refine ⟨extended,post,next,step.advance hw old,?_⟩
  intro j lo hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact step
  · exact checks j lo lt

end Kernel.Proofs.Direct.NicAdmin.Mac
