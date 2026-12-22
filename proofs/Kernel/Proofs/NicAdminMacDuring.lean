import Kernel.Proofs.NicAdminMacSlice
import Kernel.Proofs.RunNmiInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k i j : Nat} {K : Check} {Z : Resume.Post}

theorem Continuing.logSpan (pre : Continuing w e sig b i)
    (hw : valid w) (hist : MacLog.At w e sig b i) (cov : CoveredPrefix e sig b i)
    (actual : traceWith e sig b i = a) (path : Span e sig K i a j c)
    (quiet : ∀ {l x y o}, K l x y o →
      RunMac.BeforeStore e (raiseSignal (sig l) x) ∧ o.mmioWrites = []) :
    Continuing w e sig b j ∧ MacLog.At w e sig b j ∧
    Span e sig (fun l x y o => K l x y o ∧ MacLog.Checks w e sig b l) i a j c := by
  refine (path.fold (fun l z => CoveredPrefix e sig b l ∧ traceWith e sig b l = z ∧
    Continuing w e sig b l ∧ MacLog.At w e sig b l ∧
    Span e sig (fun n x y o => K n x y o ∧ MacLog.Checks w e sig b n) i a l z)
    ⟨cov,actual,pre,hist,.zero _ _⟩ ?_).2.2
  rintro l x y o ⟨cover,state,old,atL,span⟩ edge check
  obtain ⟨extended,out,obs⟩ := edge.actual state cover
  obtain ⟨cpu,empty⟩ := quiet check
  subst x
  obtain ⟨chk,mode⟩ := old.kernel hw atL cpu (by rw [obs]; exact empty)
  exact ⟨extended,out,mode,chk.advance hw atL,span.snoc edge ⟨check,chk⟩⟩

theorem Continuing.prefix (pre : Continuing w e sig b i)
    (hw : valid w) (hist : MacLog.At w e sig b i) (cov : CoveredPrefix e sig b i)
    (actual : traceWith e sig b i = a) (plan : Resume.PrefixPlan e sig K i a Z)
    (quiet : ∀ {l x y o}, K l x y o →
      RunMac.BeforeStore e (raiseSignal (sig l) x) ∧ o.mmioWrites = []) :
    Resume.PrefixPlan e sig (fun l x y o => K l x y o ∧ MacLog.Checks w e sig b l) i a
      (fun j y => Z j y ∧ Continuing w e sig b j ∧ MacLog.At w e sig b j) := by
  intro n lo
  rcases plan n lo with ⟨l,x,path,hi,post⟩ | ⟨x,path⟩
  · obtain ⟨mode,next,checked⟩ := pre.logSpan hw hist cov actual path quiet
    exact .inl ⟨l,x,checked,hi,post,mode,next⟩
  · exact .inr ⟨x,(pre.logSpan hw hist cov actual path quiet).2.2⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
