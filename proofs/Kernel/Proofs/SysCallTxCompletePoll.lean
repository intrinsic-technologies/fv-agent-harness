import Kernel.Proofs.SlotModelWrites
import X86Proofs.Instructions.Setcc.Operation

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {u y : View}

theorem hiAddr : (0x209619 : Addr) + 7 + (0x4213c5#32).signExtend 64 = 0x62a9e5#64 := by
  decide

theorem hiInside : Inside Inputs (0x62a9e5#64) 1 :=
  ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl ⟨by simp at lo; omega,by simp at hi; omega⟩)⟩

theorem setcc_eq (a b : Bool) : (setccSpec a = setccSpec b) ↔ a = b := by
  cases a <;> cases b <;> decide

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
