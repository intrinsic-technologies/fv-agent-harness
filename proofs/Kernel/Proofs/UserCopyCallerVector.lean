import Kernel.Proofs.UserCopyCallerPlans
import Kernel.Proofs.UserCopyCallerVectorBase
import Kernel.Proofs.UserCopyCallerPlanReplay
import Kernel.Proofs.FamilyVectorIOReadParkServiceAccess
import Kernel.Proofs.VisitVectorWriteFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

caller_plan [
  Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanXKS0 => Kernel.Proofs.Direct.CopyGuard.readTrapPlanXKS0,
  Kernel.Proofs.Direct.SlotModel.SysTransition.writeTrapPlanSK0 => Kernel.Proofs.Direct.CopyGuard.writeTrapPlanSK0,
  Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanSK0 => Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanUSK0,
  Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublicS0 => Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublicUS0,
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublicS0 => Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublicUS0
] in
  Kernel.Proofs.Direct.SlotModel.VectorIO.readvTrapPlanS0
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevTrapPlanF0
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit.writevBodyFilter

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

theorem _root_.Kernel.Proofs.Direct.CopyGuard.readvParkTypedS0
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 2) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (CopyGuard.WithSite e sig (Schedule.roundSlot first n)
        (SegCheckS0 w e sig (Schedule.roundSlot first n ≠ 0)
          (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a)) m j a
      (fun _ c => HighCert.TrapResult NoDev w e a
          (ReadvDoneS w (Schedule.retrySp idle - 376) 0x20858a (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨ready,call,env,fs,pool⟩ := ParkHandler.readvEntry h nr
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.VectorIO.readvTrapPlanS0
    (C := Schedule.roundSlot first n ≠ 0) (sig := sig) (j := j) h.facts.boot.2.1
    call env id ready h.facts.segments fs pool (SysTransition.parkCode h.facts)

theorem _root_.Kernel.Proofs.Direct.CopyGuard.writevParkTypedOf
    (calls : SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysTransition.WriteFileCalls)
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 3) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (CopyGuard.WithSite e sig (Schedule.roundSlot first n)
        (SegCheckS0 w e sig (Schedule.roundSlot first n ≠ 0) (HighCopy.PoolLog w) j a)) m j a
      (fun _ c => HighCert.TrapResult NoDev w e a
          (Writev.WritevDoneF w (Schedule.retrySp idle - 376) 0x20858a (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨ready,call,env,deep,fs,io⟩ := Writev.ParkHandler.writevEntry h nr
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalF.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevTrapPlanW
    (C := Schedule.roundSlot first n ≠ 0) (sig := sig) (j := j) h.facts.boot.2.1 call env deep id
    calls ready h.facts.segments fs io (SysTransition.parkCode h.facts)

end Kernel.Proofs.Direct.SlotModel.VectorIO
