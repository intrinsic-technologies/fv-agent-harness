import Harness.Proofs.ProcessSlotRegAluStep
import Kernel.Proofs.UserStepBusRegAluBinary

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.RegAlu
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct.UserStepBus

theorem rule_sub_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x29, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32R32Effect ip 3
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_r32_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_r32_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x39, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR64R64Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r64_r64_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r64_r64_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR64R64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x39, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32R32Effect ip 3
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_r32_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_r32_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x01, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR64R64Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r64_r64_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r64_r64_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR64R64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
    Certified [0x01, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32R32Effect ip 2
      (gprNumber 0 0 (modrmRm modrm)) (gprNumber 0 0 (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_r32_effect_step ip modrm hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_r32_effect_step ip modrm hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x01, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32R32Effect ip 3
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_r32_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_r32_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r64_r64_rev (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x2B, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR64R64Effect ip
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r64_r64_rev_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r64_r64_rev_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR64R64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r32_r32_rev (modrm : UInt8) (hmod : modrmMod modrm = 3) :
    Certified [0x2B, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32R32Effect ip 2
      (gprNumber 0 0 (modrmReg modrm)) (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_r32_rev_effect_step ip modrm hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_r32_rev_effect_step ip modrm hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r32_r32_rev_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x2B, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32R32Effect ip 3
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_r32_rev_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_r32_rev_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r64_r64_rev (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x3B, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR64R64Effect ip
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r64_r64_rev_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r64_r64_rev_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR64R64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_r32_rev (modrm : UInt8) (hmod : modrmMod modrm = 3) :
    Certified [0x3B, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32R32Effect ip 2
      (gprNumber 0 0 (modrmReg modrm)) (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_r32_rev_effect_step ip modrm hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_r32_rev_effect_step ip modrm hmod
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_r32_rev_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x3B, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32R32Effect ip 3
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_r32_rev_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_r32_rev_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r64_r64_rev (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x03, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR64R64Effect ip
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r64_r64_rev_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r64_r64_rev_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR64R64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_r32_rev (modrm : UInt8) (hmod : modrmMod modrm = 3) :
    Certified [0x03, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32R32Effect ip 2
      (gprNumber 0 0 (modrmReg modrm)) (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_r32_rev_effect_step ip modrm hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_r32_rev_effect_step ip modrm hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_r32_rev_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x03, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32R32Effect ip 3
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_r32_rev_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_r32_rev_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

end Harness.Proofs.ProcessSlotTransport.RegAlu
