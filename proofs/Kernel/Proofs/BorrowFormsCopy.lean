import Kernel.Proofs.BorrowFormsHandoff
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.Loop
import X86Proofs.Instructions.And.Generated.RR.Step
import Kernel.Proofs.BorrowForms

namespace Kernel.Proofs.Direct.Borrow
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

irq_rule X86Proofs.and_r32_r32_rex_step

def and32X (rex m : UInt8) : Form :=
  Form.alu [rex,0x21,m] (rmReg rex m) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32) ((x.reg (srcReg rex m)).setWidth 32)

theorem and32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (and32X rex m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_r32_rex_step s h rex m hr hm hc lo

theorem and32X_local (rex m) : Local (and32X rex m) :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Borrow
