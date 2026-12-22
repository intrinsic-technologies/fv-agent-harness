import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Cmp.Generated.RR.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

irq_rule X86Proofs.nop_66_step
irq_rule X86Proofs.cmp_r64_r64_step

def cmp64 (rex m : UInt8) : Form :=
  flagOp [rex,0x39,m] 0 fun x _ =>
    cmpSpec (x.reg (rmReg rex m)) (x.reg (srcReg rex m))

theorem cmp64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (cmp64 rex m) := by
  apply flagOp_ok
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

def nop2 : Form where
  bytes := [0x66,0x90]
  book := record 2 .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+2,x.regs,x.flags,.none⟩

theorem nop2_ok : Verified nop2 := by
  intro _ _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.nop_66_step s h.armed (encodedAt h hc) hc.low
  exact ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

end Kernel.Proofs.Direct.Form
