import Harness.Proofs.ProcessSlotRegAluAck
import Harness.Proofs.ProcessSlotRegAluReg
import Harness.Proofs.ProcessSlotRegAluImm
import Harness.Proofs.ProcessSlotRegAluExtra
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin pin_eq_pinned)

theorem RegAlu.certified {bytes : List UInt8} {keepCF : Bool}
    (h : RegAlu bytes keepCF) : RegAlu.Certified bytes keepCF := by
  cases h with
  | sub_r64_r64 rex modrm hrex hmod =>
    exact RegAlu.sub64 rex modrm hrex hmod
  | sub_r32_r32 modrm hmod =>
    exact RegAlu.sub32 modrm hmod
  | sub_r32_r32_rex rex modrm hrex hmod =>
    exact RegAlu.rule_sub_r32_r32_rex rex modrm hrex hmod
  | cmp_r64_r64 rex modrm hrex hmod =>
    exact RegAlu.rule_cmp_r64_r64 rex modrm hrex hmod
  | cmp_r32_r32 modrm hmod =>
    exact RegAlu.cmp32 modrm hmod
  | cmp_r32_r32_rex rex modrm hrex hmod =>
    exact RegAlu.rule_cmp_r32_r32_rex rex modrm hrex hmod
  | add_r64_r64 rex modrm hrex hmod =>
    exact RegAlu.rule_add_r64_r64 rex modrm hrex hmod
  | add_r32_r32 modrm hmod =>
    exact RegAlu.rule_add_r32_r32 modrm hmod
  | add_r32_r32_rex rex modrm hrex hmod =>
    exact RegAlu.rule_add_r32_r32_rex rex modrm hrex hmod
  | sub_r64_imm8 rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_sub_r64_imm8 rex modrm imm hrex hmod hreg
  | sub_r32_imm8 modrm imm hmod hreg =>
    exact RegAlu.rule_sub_r32_imm8 modrm imm hmod hreg
  | sub_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_sub_r32_imm8_rex rex modrm imm hrex hmod hreg
  | cmp_r64_imm8 rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_cmp_r64_imm8 rex modrm imm hrex hmod hreg
  | cmp_r32_imm8 modrm imm hmod hreg =>
    exact RegAlu.rule_cmp_r32_imm8 modrm imm hmod hreg
  | cmp_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_cmp_r32_imm8_rex rex modrm imm hrex hmod hreg
  | cmp_r16_imm8 modrm imm hmod hreg =>
    exact RegAlu.rule_cmp_r16_imm8 modrm imm hmod hreg
  | cmp_r16_imm8_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_cmp_r16_imm8_rex rex modrm imm hrex hmod hreg
  | add_r64_imm8 rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_add_r64_imm8 rex modrm imm hrex hmod hreg
  | add_r32_imm8 modrm imm hmod hreg =>
    exact RegAlu.rule_add_r32_imm8 modrm imm hmod hreg
  | add_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_add_r32_imm8_rex rex modrm imm hrex hmod hreg
  | sub_r64_imm32 rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_sub_r64_imm32 rex modrm imm hrex hmod hreg
  | sub_r32_imm32 modrm imm hmod hreg =>
    exact RegAlu.rule_sub_r32_imm32 modrm imm hmod hreg
  | sub_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_sub_r32_imm32_rex rex modrm imm hrex hmod hreg
  | cmp_r64_imm32 rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_cmp_r64_imm32 rex modrm imm hrex hmod hreg
  | cmp_r32_imm32 modrm imm hmod hreg =>
    exact RegAlu.rule_cmp_r32_imm32 modrm imm hmod hreg
  | cmp_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_cmp_r32_imm32_rex rex modrm imm hrex hmod hreg
  | add_r64_imm32 rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_add_r64_imm32 rex modrm imm hrex hmod hreg
  | add_r32_imm32 modrm imm hmod hreg =>
    exact RegAlu.rule_add_r32_imm32 modrm imm hmod hreg
  | add_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_add_r32_imm32_rex rex modrm imm hrex hmod hreg
  | sub_rax_imm32 rex imm hrex =>
    exact RegAlu.rule_sub_rax_imm32 rex imm hrex
  | sub_eax_imm32 imm =>
    exact RegAlu.rule_sub_eax_imm32 imm
  | cmp_rax_imm32 rex imm hrex =>
    exact RegAlu.rule_cmp_rax_imm32 rex imm hrex
  | cmp_eax_imm32 imm =>
    exact RegAlu.rule_cmp_eax_imm32 imm
  | add_rax_imm32 rex imm hrex =>
    exact RegAlu.rule_add_rax_imm32 rex imm hrex
  | add_eax_imm32 imm =>
    exact RegAlu.rule_add_eax_imm32 imm
  | inc_r64 rex modrm hrex hmod hreg =>
    exact RegAlu.rule_inc_r64 rex modrm hrex hmod hreg
  | inc_r32 modrm hmod hreg =>
    exact RegAlu.rule_inc_r32 modrm hmod hreg
  | inc_r32_rex rex modrm hrex hmod hreg =>
    exact RegAlu.rule_inc_r32_rex rex modrm hrex hmod hreg
  | dec_r64 rex modrm hrex hmod hreg =>
    exact RegAlu.rule_dec_r64 rex modrm hrex hmod hreg
  | dec_r32 modrm hmod hreg =>
    exact RegAlu.rule_dec_r32 modrm hmod hreg
  | dec_r32_rex rex modrm hrex hmod hreg =>
    exact RegAlu.rule_dec_r32_rex rex modrm hrex hmod hreg
  | neg_r64 rex modrm hrex hmod hreg =>
    exact RegAlu.rule_neg_r64 rex modrm hrex hmod hreg
  | neg_r32 modrm hmod hreg =>
    exact RegAlu.rule_neg_r32 modrm hmod hreg
  | neg_r32_rex rex modrm hrex hmod hreg =>
    exact RegAlu.rule_neg_r32_rex rex modrm hrex hmod hreg
  | sub_r64_r64_rev rex modrm hrex hmod =>
    exact RegAlu.rule_sub_r64_r64_rev rex modrm hrex hmod
  | sub_r32_r32_rev modrm hmod =>
    exact RegAlu.rule_sub_r32_r32_rev modrm hmod
  | sub_r32_r32_rev_rex rex modrm hrex hmod =>
    exact RegAlu.rule_sub_r32_r32_rev_rex rex modrm hrex hmod
  | cmp_r64_r64_rev rex modrm hrex hmod =>
    exact RegAlu.rule_cmp_r64_r64_rev rex modrm hrex hmod
  | cmp_r32_r32_rev modrm hmod =>
    exact RegAlu.rule_cmp_r32_r32_rev modrm hmod
  | cmp_r32_r32_rev_rex rex modrm hrex hmod =>
    exact RegAlu.rule_cmp_r32_r32_rev_rex rex modrm hrex hmod
  | add_r64_r64_rev rex modrm hrex hmod =>
    exact RegAlu.rule_add_r64_r64_rev rex modrm hrex hmod
  | add_r32_r32_rev modrm hmod =>
    exact RegAlu.rule_add_r32_r32_rev modrm hmod
  | add_r32_r32_rev_rex rex modrm hrex hmod =>
    exact RegAlu.rule_add_r32_r32_rev_rex rex modrm hrex hmod
  | cmp_r8_r8 modrm hmod hreg8 hrm8 =>
    exact RegAlu.rule_cmp_r8_r8 modrm hmod hreg8 hrm8
  | cmp_r8_r8_rex rex modrm hrex hmod =>
    exact RegAlu.rule_cmp_r8_r8_rex rex modrm hrex hmod
  | neg_r8 modrm hmod hreg hrm8 =>
    exact RegAlu.rule_neg_r8 modrm hmod hreg hrm8
  | neg_r8_rex rex modrm hrex hmod hreg =>
    exact RegAlu.rule_neg_r8_rex rex modrm hrex hmod hreg
  | cmp_r8_imm8 modrm imm hmod hreg hrm8 =>
    exact RegAlu.rule_cmp_r8_imm8 modrm imm hmod hreg hrm8
  | cmp_r8_imm8_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_cmp_r8_imm8_rex rex modrm imm hrex hmod hreg
  | add_r8_imm8 modrm imm hmod hreg hrm8 =>
    exact RegAlu.rule_add_r8_imm8 modrm imm hmod hreg hrm8
  | add_r8_imm8_rex rex modrm imm hrex hmod hreg =>
    exact RegAlu.rule_add_r8_imm8_rex rex modrm imm hrex hmod hreg
  | cmp_al_imm8 imm =>
    exact RegAlu.rule_cmp_al_imm8 imm

theorem regAluSteps : RegAluSteps := by
  intro home live guest w e sig b j p s t known bytes keepCF form
  exact form.certified.step (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    (known := known) (by simp)

theorem regAluTransport : RegAluTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨keepCF,encoding,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  obtain ⟨user',clear',root,mapped',ag⟩ := regAluSteps (guest := guest) (sig := sig)
    (j := j) (p := p) (s := s) (t := t) encoding boot cov user step event clear mapped ready
    agree code gstep
  refine ⟨user',clear',root,mapped',⟨?_,ag.bytes⟩⟩
  exact ⟨ag.regs.rip,ag.regs.gpr,fun i hi =>
    ag.regs.flags i ⟨hi.1,le i hi⟩,ag.regs.xmm,ag.regs.mxcsr⟩

end Harness.Proofs.ProcessSlotTransport
