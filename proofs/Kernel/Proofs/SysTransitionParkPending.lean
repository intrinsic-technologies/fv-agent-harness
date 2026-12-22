import Kernel.Proofs.RunServiceParkEffects
import Kernel.Proofs.NetRunPendingDenial

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessRun (field field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a y : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {idle flag : Bool}
  {j l m : Nat}

theorem live_of_runnable {v : Fin 16}
    (run : SlotModel.Schedule.stateWord a.cpu.external v = 1) : Transport.live lm a v := by
  have eq : (field a v lm.procStateOff).toBitVec = 1 :=
    (field_load a v (off := 688) (by decide)).symm.trans run
  change field a v lm.procStateOff = 1 ∨ field a v lm.procStateOff = 2
  exact .inl (UInt32.toBitVec_inj.mp eq)

variable [Kernel.Proofs.NetworkConfig]

theorem ParkReturn.pending (r : ParkReturn w e sig b u ret idle flag nr j a m l y) :
    SlotModel.NetRun.Denial.PendingAll a.cpu.external y.cpu.external :=
  fun v run p => p.peer (r.preserved v (live_of_runnable run))

end Kernel.Proofs.Direct.RunGuardCold
