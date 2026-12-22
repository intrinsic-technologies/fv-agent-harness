import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Reply stateCell raxCell rax_nat AtSchedule check_runnable
  check_block check_seek result_store unwind)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

def replyCost (r : Addr) := if r = kBlock then 16 else 14

variable {i : Fin 16} {x : View}

theorem storeFrame (i : Fin 16) (m : Ram) (v : Addr) :
    Frame (SysTransition.OutsideCall i) m (memStore m (raxCell i) v) := by
  have ra := rax_nat i
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  apply hp.1
  unfold Window
  rw [Schedule.procTF_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.SysSeek
