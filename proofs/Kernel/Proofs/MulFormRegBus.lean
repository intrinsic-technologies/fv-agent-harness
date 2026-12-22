import Kernel.Proofs.MulFormReg

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)

theorem mulRegRun {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s : X86.State σ} {bytes : List UInt8} {E : X86Proofs.Effect}
    (form : MulRegInput s bytes E) (ready : ReadyToStep s)
    (code : CodeIn (codeRange s.RIP bytes) s) :
    ∃ t, X86.Machine.step s translation events = some (.next t) ∧ ReadyToStep t ∧ E.Holds s t := by
  cases form with
  | mulR64 rex modrm hr hm hg =>
    exact mul_r64_effect_step s.RIP rex modrm hr hm hg s ready code rfl
  | mulR32 modrm hm hg =>
    exact mul_r32_effect_step s.RIP modrm hm hg s ready code rfl
  | mulR32Rex rex modrm hr hm hg =>
    exact mul_r32_rex_effect_step s.RIP rex modrm hr hm hg s ready code rfl
  | imulR64 rex modrm hr hm hg =>
    exact imul_r64_effect_step s.RIP rex modrm hr hm hg s ready code rfl
  | imulR32 modrm hm hg =>
    exact imul_r32_effect_step s.RIP modrm hm hg s ready code rfl
  | imulR32Rex rex modrm hr hm hg =>
    exact imul_r32_rex_effect_step s.RIP rex modrm hr hm hg s ready code rfl
  | divR64 rex modrm hr hm hg hd =>
    exact div_r64_effect_step s.RIP rex modrm hr hm hg s ready code ⟨rfl, hd⟩
  | divR32 modrm hm hg hd =>
    exact div_r32_effect_step s.RIP modrm hm hg s ready code ⟨rfl, hd⟩
  | divR32Rex rex modrm hr hm hg hd =>
    exact div_r32_rex_effect_step s.RIP rex modrm hr hm hg s ready code ⟨rfl, hd⟩
  | idivR64 rex modrm hr hm hg hd =>
    exact idiv_r64_effect_step s.RIP rex modrm hr hm hg s ready code ⟨rfl, hd⟩
  | idivR32 modrm hm hg hd =>
    exact idiv_r32_effect_step s.RIP modrm hm hg s ready code ⟨rfl, hd⟩
  | idivR32Rex rex modrm hr hm hg hd =>
    exact idiv_r32_rex_effect_step s.RIP rex modrm hr hm hg s ready code ⟨rfl, hd⟩
  | imulR64R64 rex hr modrm hm =>
    exact imul_r64_r64_effect_step s.RIP rex hr modrm hm s ready code rfl
  | imulR32R32 modrm hm =>
    exact imul_r32_r32_effect_step s.RIP modrm hm s ready code rfl
  | imulR32R32Rex rex hr modrm hm =>
    exact imul_r32_r32_rex_effect_step s.RIP rex hr modrm hm s ready code rfl
  | imulR64R64Imm8 rex hr modrm hm imm =>
    exact imul_r64_r64_imm8_effect_step s.RIP rex hr modrm hm imm s ready code rfl
  | imulR32R32Imm8 modrm hm imm =>
    exact imul_r32_r32_imm8_effect_step s.RIP modrm hm imm s ready code rfl
  | imulR32R32Imm8Rex rex hr modrm hm imm =>
    exact imul_r32_r32_imm8_rex_effect_step s.RIP rex hr modrm hm imm s ready code rfl
  | imulR64R64Imm32 rex hr modrm hm imm =>
    exact imul_r64_r64_imm32_effect_step s.RIP rex hr modrm hm imm s ready code rfl
  | imulR32R32Imm32 modrm hm imm =>
    exact imul_r32_r32_imm32_effect_step s.RIP modrm hm imm s ready code rfl
  | imulR32R32Imm32Rex rex hr modrm hm imm =>
    exact imul_r32_r32_imm32_rex_effect_step s.RIP rex hr modrm hm imm s ready code rfl

armed_rule Kernel.Proofs.Direct.UserStepBus.mulRegRun

theorem mulRegArmed : MulRegArmed :=
  @Lib.Kernel.Proofs.Direct.UserStepBus.mulRegRun

end Kernel.Proofs.Direct.UserStepBus
