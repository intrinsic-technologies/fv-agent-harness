import Kernel.Proofs.IngressRunGuard
import Kernel.Proofs.UserMapRunRegs
import Kernel.Proofs.BranchJump
import Kernel.Proofs.ImmediateFamilyRules
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.PrepPciRegs

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def budgetSub (rex m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (rex :: 0x83 :: m :: immBytes 8 v) (rmReg rex m) 0 fun x _ =>
    subSpec ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem budgetSub_ok (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (budgetSub rex m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.sub_r32_imm8_rex_step s h rex m v hr hm hu hc lo

theorem ip208d23 : Site 0x208d23 (UserMap.sub64 0x48 0xd8) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d26 : Site 0x208d26 (budgetSub 0x41 0xec 1) :=
  ⟨budgetSub_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d2a : Site 0x208d2a (PrepCert.Form.setByte 2 0xc1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 2 0xc1 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d2d : Site 0x208d2d (IngressFilter.cmpRax 0x48 0xbebc1ff) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d33 : Site 0x208d33 (Form.jcc32 7 0x197) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208d39 : Site 0x208d39 (PrepCert.Form.testBytes 0xc9) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xc9 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d3b : Site 0x208d3b (Form.jcc 4 0xd3) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208d3d : Site 0x208d3d (Form.jmp32 0x18e) :=
  ⟨Form.jmp32_ok _,
    Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208d5b : Site 0x208d5b (PrepPci.cmpEax 0x3028) :=
  ⟨PrepPci.cmpEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208d60 : Site 0x208d60 (Form.jcc32 5 0x16a) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209cb2 : Site 0x209cb2 (UserMap.sub64 0x4c 0xe8) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209cb5 : Site 0x209cb5 (budgetSub 0x41 0xee 1) :=
  ⟨budgetSub_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209cb9 : Site 0x209cb9 (PrepCert.Form.setByte 2 0xc2) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 2 0xc2 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209cbc : Site 0x209cbc (Form.imm32 0xb9 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209cc1 : Site 0x209cc1 (IngressFilter.cmpRax 0x48 0xbebc1ff) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209cc7 : Site 0x209cc7 (Form.jcc 7 0x21) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209cc9 : Site 0x209cc9 (PrepCert.Form.testBytes 0xd2) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xd2 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209ccb : Site 0x209ccb (Form.jcc 4 0xd3) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ccd : Site 0x209ccd (Form.jmp8 0x1b) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Probe
