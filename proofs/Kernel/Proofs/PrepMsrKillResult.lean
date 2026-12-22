import Kernel.Proofs.PrepMsrKillParked
import Kernel.Proofs.PrepMsrKillResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun (lm fieldAddr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (result)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep ExitMachine)
open Kernel.Proofs.Direct.SlotModel.Schedule (Parked modeAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l : Nat} {p i : Fin 16} {orig a b c : PlatformState} {x y : View} {m : Ram}

theorem InactiveExit.callerMode (out : InactiveExit w e sig k a p i j b)
    (mem : Frame Inputs (result b.cpu.external i 9) m)
    (mode : memLoad a.cpu.external (modeAddr p) 32 = 0) :
    memLoad m (modeAddr p) 32 = 0 := by
  have run := (role_words out.roles p).1.symm.trans out.victim.caller
  have r : Parked p (pidWord a.cpu.external p)
      (memLoad a.cpu.external (Direct.Schedule.procTF p + 112) 64) a.cpu.external :=
    ⟨run,rfl,rfl,mode⟩
  exact (out.parkedAfter r out.victim.distinct mem).mode

end Kernel.Proofs.Direct.SlotModel.Kill
