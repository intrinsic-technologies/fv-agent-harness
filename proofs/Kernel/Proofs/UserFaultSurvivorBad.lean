import Kernel.Proofs.UserFaultSurvivorSegs
import Kernel.Proofs.SysTransitionInvalidReturn
import Kernel.Proofs.SysTransitionTrapResume

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (AtRestore modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (FaultSelection AtBadExit CanResume slotNum
  current_load badExitCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {base b f : PlatformState} {v : Fin 16} {fs : Addr}

theorem slotWord (v : Fin 16) : (slotNum v).setWidth 32 = v.val.toUInt32.toBitVec := by
  unfold slotNum
  revert v
  decide

theorem restoreCurrent (h : AtRestore v f.cpu.external (view f)) :
    ramReadU32 f.cpu.external ProcessRun.lm.currentSlotAddr = v.val.toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  rw [← current_load]
  exact h.active.trans (slotWord v)

variable [Kernel.Proofs.NetworkConfig]

theorem FaultLoaded.selection (h : FaultLoaded w e v fs b f)
    (word : memLoad f.cpu.external 0x123ff48 64 = 0x20749b)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0) : FaultSelection v (view f) :=
  ⟨h.atRestore.pc,h.atRestore.saved.off,h.atRestore.saved.tf,h.atRestore.sp,word,mode⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
