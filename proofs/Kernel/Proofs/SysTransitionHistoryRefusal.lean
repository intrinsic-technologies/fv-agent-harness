import Kernel.Proofs.SlotModelHistorySchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

slot_history Safe.Cert.retTo
slot_history Safe.epilogue
slot_history Safe.reject
slot_history Safe.routeNetTx
slot_history Safe.routeNetRx
slot_history Safe.routeReadApiToken
slot_history Safe.select_raw
slot_history Safe.select_service
slot_history Safe.pointer_check
slot_history Safe.raw_denied
slot_history Safe.raw_denied_at
slot_history Safe.unknown
slot_history Safe.Origin.fresh
slot_history Safe.Origin.denied
slot_history Safe.Origin.deny_answer
slot_history Safe.Origin.unknown_answer

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i : Fin 16} {ip : Addr} {j k : Nat}

theorem unknownLogged (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e)
    (nr : 37 ≤ (regRax (traceWith e sig b j).cpu).toNat) :
    Resume.PlanCost e sig (Step w e sig) 184 k a
      (Scheduled w e sig b j i ip k a 184 noSys) :=
  answerPlan src he (History.Safe.Origin.unknown_answer src.origin nr)

theorem rawDeniedLogged (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e)
    (other : ¬ Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (raw : ServiceNumber (regRax (traceWith e sig b j).cpu)) :
    Resume.PlanCost e sig (Step w e sig) 200 k a
      (Scheduled w e sig b j i ip k a 200 denied) :=
  answerPlan src he (History.Safe.Origin.deny_answer src.origin other raw)

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
