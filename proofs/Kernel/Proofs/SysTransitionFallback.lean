import Kernel.Proofs.SysTransitionBad
import Kernel.Proofs.SysTransitionSelected

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.SlotModel.Schedule (Restored AtFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {i : Fin 16} {ret : Addr}

theorem bad_sysret (h : Restored i ret x y) (jump : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (mode : y.regs[0] = 0) (bad : ¬ValidReturn y.ram)
    (cur : ramReadU32 y.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Cert (5 + rejectionCost y.ram + 15) y
      (fun v => ∃ z, AtFrame y.ram 0x2071c8 z ∧ BadCall i z v) := by
  refine (selected_bad h jump mode bad).bind (m := 15) fun z frame => ?_
  exact (trap_bad_return frame cur).weaken fun _ r => ⟨z,frame,r⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
