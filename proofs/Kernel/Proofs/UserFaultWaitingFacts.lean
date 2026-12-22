import Kernel.Proofs.UserFaultWaitingCut
import Kernel.Proofs.UserFaultDecisionFacts
import Kernel.Proofs.FlowCertAssemblyFaultResources

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

theorem FaultDecision.waiting {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y c : PlatformState} {k m t : Nat} {i : Fin 16} {o : StepObs}
    (h : FaultDecision w e sig b k x y i m t c)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (tr : UserRun.Transition w e sig b k x i y o)
    (log : UserRun.UserEdge w e sig b i k x y o) (eq : traceWith e sig b k = x)
    (common : Assembly.Commons w e sig b t c) :
    WaitingScan w e sig b t c none 0x20749b :=
  h.waitingOf p.boot src eq h.facts common (h.resources p src tr log)

end Kernel.Proofs.Direct.RunGuardCold
