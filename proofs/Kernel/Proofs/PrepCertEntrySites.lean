import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepMapLift
import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Site.recorded {pc : Addr} {bs : List UInt8} {len : Nat} {use : Use} {f : Addr → Bool}
    {g : View → Prop} {act : View → Sample → Effect}
    (checked : Verified ⟨bs,record len use f,g,act,record_fp len use f⟩)
    (stable : Local ⟨bs,record len use f,g,act,record_fp len use f⟩) (bytes : Encoded pc bs)
    (running : pc ≠ 0x208000 ∧ pc ≠ 0x2074a0)
    (upper : ∀ (x : View) (sample : Sample) (i : Fin 32), 16 ≤ i.val →
      (act x sample).regs[i] = x.regs[i])
    (df : ∀ x sample, dfBit (act x sample).flags = dfBit x.flags) :
    Site pc ⟨bs,record len use f,g,act,record_fp len use f⟩ :=
  ⟨checked,stable,bytes,running,⟨len,use,f,rfl⟩,upper,df⟩

macro "prep_site " checked:term:max " with " stable:term:max : tactic => `(tactic|
  exact Site.recorded $checked $stable (by decide +kernel) (by decide) (by prep_upper) (by prep_df))

macro "prep_reg_site " checked:term:max : tactic => `(tactic|
  prep_site $checked with (Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)))

namespace Entry

theorem ip20a4d0 : Site 0x20a4d0 (Direct.Form.signed32 0x48 0xc0 0xffffffff) := by
  prep_reg_site (Form.signed32_ok 0x48 0xc0 0xffffffff (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20a4d7 : Site 0x20a4d7 (PrepMap.cmpImm32 0xff 0x2badb002) := by
  prep_reg_site (PrepMap.cmpImm32_prep 0xff 0x2badb002 rfl rfl)

theorem ip20a4dd : Site 0x20a4dd (Form.jccNear 5 0x606) := by
  prep_reg_site (Form.jccNear_ok 5 0x606)

theorem ip20a4e3 : Site 0x20a4e3 (Direct.Form.imm32 0xb9 0x62b000) := by
  prep_reg_site (Form.imm32_ok 0xb9 0x62b000 (by decide))

theorem ip20a4e8 : Site 0x20a4e8 (Direct.Form.cmpImm32 0x48 0xf9 0x800000) := by
  prep_reg_site (Form.cmpImm32_ok 0x48 0xf9 0x800000 (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20a4ef : Site 0x20a4ef (Form.jccNear 7 0x5f4) := by
  prep_reg_site (Form.jccNear_ok 7 0x5f4)

theorem ip20a4f5 : Site 0x20a4f5 (Direct.Form.move32 0xf1) := by
  prep_reg_site (Form.move32_ok 0xf1 rfl)

theorem ip20a4f7 : Site 0x20a4f7 (PrepMap.and32Imm8 0xe1 3) := by
  prep_reg_site (PrepMap.and32Imm8_prep 0xe1 3 rfl rfl)

theorem ip20a4fa : Site 0x20a4fa (Form.jccNear 5 0x5e9) := by
  prep_reg_site (Form.jccNear_ok 5 0x5e9)

theorem ip20a500 : Site 0x20a500 (Form.push 0x55) := by
  prep_site (Form.push_ok 0x55 (by decide))
    with (Form.push_local 0x55)

theorem ip20a501 : Site 0x20a501 (Direct.Form.move 0x48 0xe5) := by
  prep_reg_site (Form.move_ok 0x48 0xe5 (by unfold RexWPrefix; decide) rfl)

theorem ip20a504 : Site 0x20a504 (Form.pushX 0x41 0x57) := by
  prep_site (Form.pushX_ok 0x41 0x57 (by unfold RexPrefix; decide) (by decide))
    with (Form.pushX_local 0x41 0x57)

theorem ip20a506 : Site 0x20a506 (Form.pushX 0x41 0x56) := by
  prep_site (Form.pushX_ok 0x41 0x56 (by unfold RexPrefix; decide) (by decide))
    with (Form.pushX_local 0x41 0x56)

theorem ip20a508 : Site 0x20a508 (Form.pushX 0x41 0x55) := by
  prep_site (Form.pushX_ok 0x41 0x55 (by unfold RexPrefix; decide) (by decide))
    with (Form.pushX_local 0x41 0x55)

theorem ip20a50a : Site 0x20a50a (Form.pushX 0x41 0x54) := by
  prep_site (Form.pushX_ok 0x41 0x54 (by unfold RexPrefix; decide) (by decide))
    with (Form.pushX_local 0x41 0x54)

theorem ip20a50c : Site 0x20a50c (Form.push 0x53) := by
  prep_site (Form.push_ok 0x53 (by decide))
    with (Form.push_local 0x53)

theorem ip20a50d : Site 0x20a50d (Direct.Form.subImm32 0x48 0xec 0xd8) := by
  prep_reg_site (Form.subImm32_ok 0x48 0xec 0xd8 (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20a514 : Site 0x20a514 (Form.move32X 0x41 0xf7) := by
  prep_reg_site (Form.move32X_ok 0x41 0xf7 (by unfold RexNoWPrefix; decide) rfl)

theorem ip20a517 : Site 0x20a517 (PrepMap.lea32 2 (.base 6 (.d32 0xc0000033))) := by
  prep_reg_site (PrepMap.lea32_prep 2 (.base 6 (.d32 0xc0000033)) (by unfold AddrMode.Valid; decide) rfl rfl)

theorem ip20a51d : Site 0x20a51d (Direct.Form.xor32 0xc9) := by
  prep_reg_site (Form.xor32_ok 0xc9 rfl)

theorem ip20a51f : Site 0x20a51f (PrepMap.cmpImm32 0xfa 0xc0001033) := by
  prep_reg_site (PrepMap.cmpImm32_prep 0xfa 0xc0001033 rfl rfl)

theorem ip20a525 : Site 0x20a525 (Form.jccNear 3 0x116) := by
  prep_reg_site (Form.jccNear_ok 3 0x116)

theorem ip20a52b : Site 0x20a52b (PrepMap.test32 0xc9) := by
  prep_reg_site (PrepMap.test32_prep 0xc9 rfl)

theorem ip20a52d : Site 0x20a52d (Form.jccNear 4 0x5a5) := by
  prep_reg_site (Form.jccNear_ok 4 0x5a5)

theorem ip20a641 : Site 0x20a641 (PrepMap.lea32 1 (.base 6 (.d8 0x34))) := by
  prep_reg_site (PrepMap.lea32_prep 1 (.base 6 (.d8 0x34)) (by unfold AddrMode.Valid; decide) rfl rfl)

theorem ip20a644 : Site 0x20a644 (Form.store32 6 (.base 5 (.d32 0xffffff40))) := by
  prep_site (Form.store32_ok 6 (.base 5 (.d32 0xffffff40)) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.store32_local 6 (.base 5 (.d32 0xffffff40)))

theorem ip20a64a : Site 0x20a64a (Form.store32 1 (.base 5 (.d32 0xffffff44))) := by
  prep_site (Form.store32_ok 1 (.base 5 (.d32 0xffffff44)) (by unfold AddrMode.Valid; decide) rfl rfl)
    with (Form.store32_local 1 (.base 5 (.d32 0xffffff44)))

theorem ip20a650 : Site 0x20a650 (Direct.Form.imm32 0xb9 1) := by
  prep_reg_site (Form.imm32_ok 0xb9 1 (by decide))

theorem ip20a655 : Site 0x20a655 (PrepMap.cmpImm32 0xfe 0x9dfcd) := by
  prep_reg_site (PrepMap.cmpImm32_prep 0xfe 0x9dfcd rfl rfl)

theorem ip20a65b : Site 0x20a65b (Form.jccNear 2 0xfffffeca) := by
  prep_reg_site (Form.jccNear_ok 2 0xfffffeca)

theorem ip20a661 : Site 0x20a661 (PrepMap.lea32 2 (.base 6 (.d32 0xfff00000))) := by
  prep_reg_site (PrepMap.lea32_prep 2 (.base 6 (.d32 0xfff00000)) (by unfold AddrMode.Valid; decide) rfl rfl)

theorem ip20a667 : Site 0x20a667 (PrepMap.cmpImm32 0xfa 0xfffcd) := by
  prep_reg_site (PrepMap.cmpImm32_prep 0xfa 0xfffcd rfl rfl)

theorem ip20a66d : Site 0x20a66d (Form.jccNear 2 0xfffffeb8) := by
  prep_reg_site (Form.jccNear_ok 2 0xfffffeb8)

theorem ip20a673 : Site 0x20a673 (PrepMap.cmpImm32 0xfe 0x11fffcc) := by
  prep_reg_site (PrepMap.cmpImm32_prep 0xfe 0x11fffcc rfl rfl)

theorem ip20a679 : Site 0x20a679 (Direct.Form.jcc 7 0xd) := by
  prep_reg_site (Form.jcc_ok 7 0xd)

theorem ip20a67b : Site 0x20a67b (Direct.Form.cmpImm32 0x49 0xff 0x62b000) := by
  prep_reg_site (Form.cmpImm32_ok 0x49 0xff 0x62b000 (by unfold RexWPrefix; decide) rfl rfl)

theorem ip20a682 : Site 0x20a682 (Form.jccNear 3 0xfffffea3) := by
  prep_reg_site (Form.jccNear_ok 3 0xfffffea3)

theorem ip20a688 : Site 0x20a688 (Direct.Form.xor32 0xc9) := by
  prep_reg_site (Form.xor32_ok 0xc9 rfl)

theorem ip20a68a : Site 0x20a68a (PrepMap.cmpImm32 0xfe 0x21a00000) := by
  prep_reg_site (PrepMap.cmpImm32_prep 0xfe 0x21a00000 rfl rfl)

theorem ip20a690 : Site 0x20a690 (Form.setByte 3 0xc1) := by
  prep_reg_site (PrepParams.RegStep.prep (Form.setByte_raw 3 0xc1 rfl (by decide)))

theorem ip20a693 : Site 0x20a693 (Form.jmpNear 0xfffffe93) := by
  prep_reg_site (Form.jmpNear_ok 0xfffffe93)

end Entry
end Kernel.Proofs.Direct.PrepCert
