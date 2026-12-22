import Kernel.Proofs.NanoTimeRequest
import Kernel.Proofs.UserCopyRunSlotBulk

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace NanoTime.Sys

variable {s ret tick : Addr} {x y z : View} {u : Fin 16}

theorem Stack.bulk (h : Direct.NanoTime.Sys.Stack s) : Inside Workspace (s-72) 80 := by
  have := h.lo
  have := h.hi
  have := h.minus72
  exact ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Request.pages (r : Request u s ret x tick z) :
    Frame (SlotInit.pages u) x.ram z.ram := by
  apply r.frame.mono
  intro p hp
  have hi := r.stack.hi
  have area := UserState.pages_area u p hp
  refine ⟨Direct.Inputs.tables area,?_⟩
  unfold BootPT.area at area
  unfold Window
  omega

theorem Request.low (r : Request u s ret x tick z) : 0x1220010 ≤ (s-72).toNat := by
  rw [r.stack.minus72]
  have := r.stack.lo
  omega

theorem Request.high (r : Request u s ret x tick z) : (s-72).toNat + 80 ≤ 0x123fff8 := by
  rw [r.stack.minus72]
  have := r.stack.hi
  omega

end NanoTime.Sys

slot_rule NanoTime.Sys.CopyInput.bulk

end Kernel.Proofs.Direct.SlotModel
