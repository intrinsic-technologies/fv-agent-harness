import Kernel.Proofs.UserFaultSurvivorBad
import Kernel.Proofs.RunGuardAnswerJournal
import Kernel.Proofs.RegistryPCJournalRestore
import Kernel.Proofs.SysTransitionFaultJump

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct
open Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_journal SlotModel.SysTransition.fault_bad

variable {i : Fin 16} {x : View}

theorem badFault (a : FaultSelection i x)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32)
    (bad : ¬ CanResume i x.ram) :
    Journal.Cert (badExitCost i x.ram) x (AtBadExit i 0x20749b x) := by
  have restore := Checked.SlotModel.Schedule.schedule_return a.pc a.strideAt a.tf a.sp a.word
    (by decide)
  refine restore.bind (m := 5 + failedChecks i x.ram + 15) fun y h => ?_
  have now := (same_current (restoredGuards h)).trans cur
  have zero : y.regs[0] = 0 := by rw [h.mode,a.mode]; rfl
  rw [← restoredChecks h]
  refine (Checked.SlotModel.SysTransition.fault_bad h zero bad).bind (m := 15) fun z frame => ?_
  exact (Checked.SlotModel.SysTransition.trap_bad_return frame now).weaken
    fun _ call => ⟨y,z,h,frame,call⟩

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtBadExit CanResume badExitCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l : Nat}
  {base b f : PlatformState} {v : Fin 16} {fs : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem FaultLoaded.fastSelection (h : FaultLoaded w e v fs b f)
    (word : memLoad f.cpu.external 0x123ff48 64 = 0x2071d0)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0) :
    SysTransition.FastSelection v 0x2071d0 (view f) :=
  ⟨h.atRestore.pc,h.atRestore.saved.off,h.atRestore.saved.tf,h.atRestore.sp,word,.inr rfl,mode⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
