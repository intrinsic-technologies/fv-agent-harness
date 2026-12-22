import Kernel.Proofs.FamilyVectorIOParkServiceAccessTick
import Kernel.Proofs.FamilyVectorIOReadParkServiceRxCheck
import Kernel.Proofs.FamilyVectorIOReap
import Kernel.Proofs.SysTransitionReadTrapSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

theorem readTrapPlanKS0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {a : PlatformState} {ret s : Addr} {j : Nat} {i : Fin 16}
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (SegCheckS0 w e sig C (UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  SysTransition.readTrapPlanXKS0 he ready seg Ci h st ctx fs arg hret kc

end Kernel.Proofs.Direct.SlotModel.VectorIO

vecxs0_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.readvParkTyped

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem readvTrapPlanS0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {t ret : Addr} {j : Nat} {a : PlatformState}
    (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (Ci : C → i ≠ 0) (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (pool : Direct.HighCopy.PoolBacked a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheckS0 w e sig C (UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.readvTrapPlanS
    he h env Ci ready seg fs pool kc

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

theorem readvParkTypedS0
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 2) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (SegCheckS0 w e sig (Schedule.roundSlot first n ≠ 0)
        (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a) m j a
      (fun _ c => HighCert.TrapResult NoDev w e a
          (ReadvDoneS w (Schedule.retrySp idle - 376) 0x20858a (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.readvParkTyped
    h nr

end Kernel.Proofs.Direct.SlotModel.VectorIO
