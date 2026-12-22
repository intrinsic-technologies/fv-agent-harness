import Kernel.Proofs.PrepMsrKillResume
import Kernel.Proofs.UserFaultGuardPop
import Kernel.Proofs.UserFaultCleanupTicks
import Kernel.Proofs.LoaderBoundaryProtected
import Kernel.Proofs.LoaderBoundaryLogRules

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun (lm fieldAddr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExitSaved exit_restore_guarded)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep followSelected trapTicks)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j l : Nat}
  {p i : Fin 16} {orig a b c d : PlatformState} {x y : View} {r : Regs} {m n : Ram}

theorem scanCurrent (mem : Frame Inputs (result m i 9) n) :
    ramReadU32 n lm.currentSlotAddr = ramReadU32 m lm.currentSlotAddr := by
  have fr : Frame (Window 0x20d1f0 4) m n := by
    refine Frame.trans ((result_fixed m i 9).mono ?_) (mem.mono ?_)
    · intro q h
      unfold Window at h
      unfold fixed Window
      exact ⟨fun _ => by omega,by omega⟩
    · exact fun _ h => SysTransition.GuardBytes.input (.inl h)
  apply UInt32.toBitVec_inj.mp
  rw [← SysTransition.current_load,← SysTransition.current_load]
  exact fr.load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

end Kernel.Proofs.Direct.SlotModel.Kill
