import Kernel.Proofs.FamilyVectorIOPark
import Kernel.Proofs.FamilyVectorIOWritePark
import Kernel.Proofs.RunServiceRamfsWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

theorem readvParkTyped (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 2) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (SegCheck w e sig (Schedule.roundSlot first n ≠ 0)
        (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a) m j a
      (fun _ c => HighCert.TrapResult NoDev w e a
          (ReadvDoneS w (Schedule.retrySp idle - 376) 0x20858a (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨ready,call,env,fs,pool⟩ := ParkHandler.readvEntry h nr
  exact readvTrapPlanS (C := Schedule.roundSlot first n ≠ 0) (sig := sig) (j := j) h.facts.boot.2.1
    call env id ready h.facts.segments fs pool (SysTransition.parkCode h.facts)

theorem Writev.writevParkTypedOf (calls : SysTransition.WriteFileCalls)
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 3) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (SegCheck w e sig (Schedule.roundSlot first n ≠ 0) (HighCopy.PoolLog w) j a) m j a
      (fun _ c => HighCert.TrapResult NoDev w e a
          (Writev.WritevDone w (Schedule.retrySp idle - 376) 0x20858a (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨ready,call,env,deep,fs,io⟩ := Writev.ParkHandler.writevEntry h nr
  exact Writev.writevTrapPlanW (C := Schedule.roundSlot first n ≠ 0) (sig := sig) (j := j)
    h.facts.boot.2.1 call env deep id calls ready h.facts.segments fs io (SysTransition.parkCode h.facts)

end Kernel.Proofs.Direct.SlotModel.VectorIO
