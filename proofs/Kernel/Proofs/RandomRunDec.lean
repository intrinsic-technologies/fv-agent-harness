import Kernel.Proofs.Registers
import Kernel.Proofs.BranchNear
import X86Proofs.Instructions.Dec.Generated.R.Step

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.dec_r32_step

def dec32 (m : UInt8) : Form :=
  let r := gprNumber 0 0 (modrmRm m)
  Form.alu [0xff,m] r 0 fun x _ =>
    decSpec (StatusFlags.ofRFLAGS x.flags) ((x.reg r).setWidth 32)

theorem dec32_ok (m : UInt8) (hm : modrmMod m = 3) (hr : modrmReg m = 1) :
    Verified (dec32 m) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.dec_r32_step s h m hm hr hc lo

theorem dec_value (f : StatusFlags) (x : BitVec 32) : (decSpec f x).1 = x - 1 := rfl

theorem dec_ne (f : StatusFlags) (x : BitVec 32) :
    condHolds 5#4 (decSpec f x).2 = !(x - 1 == 0) := rfl

theorem ip206b28 : Site 0x206b28 (dec32 0xc8) :=
  ⟨dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip206b2a : Site 0x206b2a (Form.jcc32 5 0xfffffe80) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.RandomRun
