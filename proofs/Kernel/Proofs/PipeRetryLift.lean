import Kernel.Proofs.ProcessPipeCallInterface
import Kernel.Proofs.ProcessPipeCallPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessPipeCall SlotModel SlotModel.SysTransition
open SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192

def LiftPlan : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a} {wr : Bool} {m P Q},
    RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let sp := if wr then retrySp idle - 104 else retrySp idle - 56
    (procWord i x.cpu.external 14).toNat = ProcessView.scalar wr →
    Resume.PlanCost e sig P m t a Q →
    (∀ v y z o, P v y z o →
      CodeCheck (fun _ => False) (handlerStores w i wr) w e sig
        (WithRx (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig)) v y z o) →
    (∀ r c, Q r c → SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (handlerPost w a i wr sp 0x20858a) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) →
    Resume.PlanCost e sig (fun v y z o => P v y z o ∧ RunGuardCold.ParkTick w e sig b v y z o)
      m t a (fun r y =>
        RunGuardCold.ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) t a m r y ∧
        AttemptFrame i a y ∧ Q r y)

end Kernel.Proofs.Direct.PipeRetry
