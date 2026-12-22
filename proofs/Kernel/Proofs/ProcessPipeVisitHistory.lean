import Kernel.Proofs.ProcessPipeVisitSilent
import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessPipeCallBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat}

theorem pipeHistory (attr : VisitAttribution) (boot : Booted pin w e b)
    (first : FirstUser (traceWith e sig b) k) (cov : CoveredPrefix e sig b (k+n))
    (journal : Rings.Journal (traceWith e sig b) k n) :
    PipeHistory (who (traceWith e sig b) k) pin (traceWith e sig b) k (k+n) := by
  constructor
  · intro t lt p wr xs event
    obtain ⟨i,j,issuer,_⟩ := attr boot first (cov.mono lt) event
    rw [physicalAttribution boot cov journal lt event issuer]
    exact issuer
  intro t lt u lu p wr xs ys i j left right ht hu number
  obtain ⟨v,a,atT,priorT⟩ := attr boot first (cov.mono lt) left
  obtain ⟨z,b',atU,priorU⟩ := attr boot first (cov.mono lu) right
  have ta : a = j := congrArg Prod.snd
    ((physicalAttribution boot cov journal lt left atT).symm.trans ht)
  have ub : b' = j := congrArg Prod.snd
    ((physicalAttribution boot cov journal lu right atU).symm.trans hu)
  subst a b'
  rcases Nat.lt_trichotomy t u with earlier | same | later
  · exact (priorU number t atT.order.2 earlier xs left).elim
  · exact same
  exact (priorT number u atU.order.2 later ys right).elim

end Kernel.Proofs.Direct.ProcessPipeVisit
