import Kernel.Proofs.BranchJump
import X86Proofs.Instructions.Dec.Generated.R.Step

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

irq_rule X86Proofs.dec_r64_step

namespace Form

def dec64 (rex m : UInt8) : Form :=
  alu [rex,0xff,m] (rmReg rex m) 0 fun x _ =>
    decSpec (StatusFlags.ofRFLAGS x.flags) (x.reg (rmReg rex m))

theorem dec64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 1) : Verified (dec64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.dec_r64_step s h rex m hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem dec64_local (rex m) : Local (dec64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Form

end Kernel.Proofs.Direct
