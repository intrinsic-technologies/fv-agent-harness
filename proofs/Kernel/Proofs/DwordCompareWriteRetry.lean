import Kernel.Proofs.DwordCompareWriteResult
import Kernel.Proofs.SysTransitionRetryPlan

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {s sp ret v : Addr} {x y z : View} {b c : PlatformState} {t : Nat}
  {J : Addr → UInt8 → Prop}

theorem ABI.retrySaves (out : ABI x s ret v z) : SysTransition.RetrySaves x z := by
  intro j hj hit
  simp at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · exact out.bx
  · exact out.bp
  · exact out.r12
  · exact out.r13
  · exact out.r14
  exact out.r15

variable [Kernel.Proofs.NetworkConfig]

theorem Completed.fresh (h : Completed w e i freshSP 0x200cae b c)
    (f : SysTransition.Fresh i x y)
    (entry : Entered w i freshSP 0x200cae y (view b)) : SysTransition.Reply i (view c) := by
  obtain ⟨_,out⟩ := h.abi
  exact entry.reply f.bx f.stride out

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
