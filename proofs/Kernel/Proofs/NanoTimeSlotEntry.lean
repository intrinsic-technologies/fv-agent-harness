import Kernel.Proofs.NanoTimeSlotForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace NanoTime

structure Conversion (p : Addr) (subDisp loadDisp : BitVec 32) : Prop where
  sub : Site p (Direct.Form.subLoad64 0x48 0 (.rip subDisp))
  subTarget : p+7+subDisp.signExtend 64 = 0x629968
  load : Site (p+7) (Direct.Form.load64 0x48 1 (.rip loadDisp))
  loadTarget : p+7+7+loadDisp.signExtend 64 = 0x20d200
  clear₁ : Site (p+14) (Direct.Form.xor32 0xd2)
  div₁ : Site (p+16) (Direct.Form.div64 0x48 0xf1)
  mul₁ : Site (p+19) (Direct.Form.imul64Imm32 0x48 0xf0 1000)
  mul₂ : Site (p+26) (Direct.Form.imul64Imm32 0x48 0xc2 1000)
  clear₂ : Site (p+33) (Direct.Form.xor32 0xd2)
  div₂ : Site (p+35) (Direct.Form.div64 0x48 0xf1)

end NanoTime

slot_rule NanoTime.inlined
slot_rule NanoTime.convert
slot_rule NanoTime.readReturn
slot_rule NanoTime.Sys.select
slot_rule NanoTime.Sys.invalid

namespace NanoTime.Sys

variable {s : Addr} {x y : View}

theorem Stack.area (h : Direct.NanoTime.Sys.Stack s) : Inside Workspace s 72 := by
  have lo := h.lo
  have hi := h.hi
  exact ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.low (h : Direct.NanoTime.Sys.Stack s) : Inside Workspace s 8 :=
  ⟨by have := (Stack.area h).1; omega,(Stack.area h).2.1,
    fun p a b => (Stack.area h).2.2 p a (by omega)⟩

end NanoTime.Sys

slot_rule NanoTime.Sys.enter

slot_rule NanoTime.Sys.splitTime

end Kernel.Proofs.Direct.SlotModel
