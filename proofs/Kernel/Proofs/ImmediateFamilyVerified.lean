import Kernel.Proofs.ImmediateFamilyRules
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.PrepPciLatch

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local macro "imm_dword " th:ident " [" args:term:max* "]" : tactic => `(tactic|
  (refine alu_ok (.inr rfl) ?_
   intro _ s h code low
   exact $th s h $args* code low))

local macro "imm_qword " th:ident " [" args:term:max* "]" : tactic => `(tactic|
  (refine alu_ok (.inl rfl) ?_
   intro _ s h code low
   have step := $th s h $args* code low
   simp only [Operand.read_reg64] at step
   exact step))

theorem imm81_ok (op : ImmOp) (mode : ImmMode) (m : UInt8) (v : BitVec 32)
    (hr : mode.Valid) (hm : modrmMod m = 3) (hu : modrmReg m = op.ext) :
    Verified (imm81 op mode m v) := by
  cases op <;> cases mode <;>
    dsimp only [imm81,immGroup,ImmMode.code,ImmMode.width,ImmMode.word,ImmMode.rm]
  · imm_dword IRQ.Library.X86Proofs.add_r32_imm32_step [m v hm hu]
  · imm_dword IRQ.Library.X86Proofs.add_r32_imm32_rex_step [_ m v hr hm hu]
  · exact addImm32_ok _ m v hr hm hu
  · exact PrepPci.orImm32_ok m v hm hu
  · imm_dword IRQ.Library.X86Proofs.or_r32_imm32_rex_step [_ m v hr hm hu]
  · exact orImm32_ok _ m v hr hm hu
  · exact PrepMemory.andImm32_ok m v hm hu
  · imm_dword IRQ.Library.X86Proofs.and_r32_imm32_rex_step [_ m v hr hm hu]
  · imm_qword IRQ.Library.X86Proofs.and_r64_imm32_step [_ m v hr hm hu]
  · imm_dword IRQ.Library.X86Proofs.sub_r32_imm32_step [m v hm hu]
  · imm_dword IRQ.Library.X86Proofs.sub_r32_imm32_rex_step [_ m v hr hm hu]
  · exact subImm32_ok _ m v hr hm hu
  · imm_dword IRQ.Library.X86Proofs.xor_r32_imm32_step [m v hm hu]
  · imm_dword IRQ.Library.X86Proofs.xor_r32_imm32_rex_step [_ m v hr hm hu]
  · imm_qword IRQ.Library.X86Proofs.xor_r64_imm32_step [_ m v hr hm hu]
  · exact PrepMap.cmpImm32_ok m v hm hu
  · exact PrepMap.cmpImm32X_ok _ m v hr hm hu
  · exact cmpImm32_ok _ m v hr hm hu

theorem imm83_ok (op : ImmOp) (mode : ImmMode) (m : UInt8) (v : BitVec 8)
    (hr : mode.Valid) (hm : modrmMod m = 3) (hu : modrmReg m = op.ext) :
    Verified (imm83 op mode m v) := by
  cases op <;> cases mode <;>
    dsimp only [imm83,immGroup,ImmMode.code,ImmMode.width,ImmMode.word,ImmMode.rm]
  · exact PrepMap.add32Imm8_ok m v hm hu
  · exact PrepCert.Form.add32Imm8X_bus _ m v hr hm hu
  · imm_qword IRQ.Library.X86Proofs.add_r64_imm8_step [_ m v hr hm hu]
  · imm_dword IRQ.Library.X86Proofs.or_r32_imm8_step [m v hm hu]
  · imm_dword IRQ.Library.X86Proofs.or_r32_imm8_rex_step [_ m v hr hm hu]
  · exact orImm8_ok _ m v hr hm hu
  · exact PrepMap.and32Imm8_ok m v hm hu
  · imm_dword IRQ.Library.X86Proofs.and_r32_imm8_rex_step [_ m v hr hm hu]
  · imm_qword IRQ.Library.X86Proofs.and_r64_imm8_step [_ m v hr hm hu]
  · imm_dword IRQ.Library.X86Proofs.sub_r32_imm8_step [m v hm hu]
  · imm_dword IRQ.Library.X86Proofs.sub_r32_imm8_rex_step [_ m v hr hm hu]
  · exact subImm8_ok _ m v hr hm hu
  · imm_dword IRQ.Library.X86Proofs.xor_r32_imm8_step [m v hm hu]
  · imm_dword IRQ.Library.X86Proofs.xor_r32_imm8_rex_step [_ m v hr hm hu]
  · imm_qword IRQ.Library.X86Proofs.xor_r64_imm8_step [_ m v hr hm hu]
  · exact cmp32_ok m v hm hu
  · exact PrepCert.Form.cmp32X_bus _ m v hr hm hu
  · refine flagOp_ok ?_
    intro _ s h code low
    have step := IRQ.Library.X86Proofs.cmp_r64_imm8_step s h _ m v hr hm hu code low
    simp only [Operand.read_reg64] at step
    exact step

end Kernel.Proofs.Direct.Form
