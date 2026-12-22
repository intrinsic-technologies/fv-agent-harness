import Kernel.Proofs.NetRunTxCursor
import Kernel.Proofs.ImmediateFamily
import Kernel.Proofs.IngressRunWord

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Guarantees Kernel.Spec.Layout
open scoped Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem

theorem ip209577 : Site 0x209577 (Direct.Form.imm81 .bxor .legacy 0xf1 0x1d000000) := by
  refine ⟨?_,Direct.Form.imm81_local _ _ _ _,by decide +kernel,by intro s t; rfl⟩
  dsimp only [Direct.Form.imm81,Direct.Form.immGroup,Direct.Form.ImmMode.code,
    Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  refine Form.alu_ok (.inr rfl) ?_
  intro _ s h code low
  exact IRQ.Library.X86Proofs.xor_r32_imm32_step s h 0xf1 0x1d000000 rfl rfl code low

variable {p : Nat} {x y z : View}

structure Command (p : Nat) (x y z : View) : Prop where
  pc : z.pc = 0x20957d
  ptr : z.regs[0] = y.regs[0]
  ctrl : z.regs[1].setWidth 32 = Direct.EgressRun.command p (x.regs[2].setWidth 32)
  call : Caller x z
  mem : z.ram = y.ram

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
