import Harness.Proofs.ProcessSlotRegAluStep
import Kernel.Proofs.UserStepBusRegAluBinary

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.RegAlu
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct.UserStepBus

theorem rule_sub_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    Certified (rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR64Imm8Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r64_imm8_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r64_imm8_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR64Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 5) :
    Certified (0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32Imm8Effect ip 3 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_imm8_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_imm8_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    Certified (rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32Imm8Effect ip 4
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
    Certified (rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR64Imm8Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r64_imm8_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r64_imm8_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR64Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 7) :
    Certified (0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32Imm8Effect ip 3 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_imm8_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_imm8_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
    Certified (rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32Imm8Effect ip 4
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r16_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 7) :
    Certified (0x66 :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR16Imm8Effect ip 4 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r16_imm8_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r16_imm8_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR16Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r16_imm8_rex (rex modrm : UInt8) (imm : BitVec 8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
    Certified (0x66 :: rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR16Imm8Effect ip 5
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r16_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r16_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR16Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified (rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR64Imm8Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r64_imm8_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r64_imm8_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR64Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Certified (0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32Imm8Effect ip 3 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_imm8_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_imm8_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified (rex :: 0x83 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32Imm8Effect ip 4
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    Certified (rex :: 0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR64Imm32Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r64_imm32_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r64_imm32_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR64Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 5) :
    Certified (0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32Imm32Effect ip 6 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_imm32_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_imm32_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    Certified (rex :: 0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32Imm32Effect ip 7
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_imm32_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_imm32_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
    Certified (rex :: 0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR64Imm32Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r64_imm32_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r64_imm32_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR64Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 7) :
    Certified (0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32Imm32Effect ip 6 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_imm32_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_imm32_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
    Certified (rex :: 0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32Imm32Effect ip 7
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_imm32_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_imm32_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified (rex :: 0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR64Imm32Effect ip
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r64_imm32_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r64_imm32_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR64Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Certified (0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32Imm32Effect ip 6 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_imm32_effect_step ip modrm imm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_imm32_effect_step ip modrm imm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified (rex :: 0x81 :: modrm :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR32Imm32Effect ip 7
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r32_imm32_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r32_imm32_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR32Imm32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_sub_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
    Certified (rex :: 0x2D :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subRaxImm32Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_rax_imm32_effect_step ip rex imm hrex
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_rax_imm32_effect_step ip rex imm hrex
  · exact fun _ _ => ⟨.reg (r := 0) (by decide), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subRaxImm32Effect]
    rw [readReg h 0 (by decide)]

theorem rule_sub_eax_imm32 (imm : BitVec 32) :
    Certified (0x2D :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subEaxImm32Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_eax_imm32_effect_step ip imm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_eax_imm32_effect_step ip imm
  · exact fun _ _ => ⟨.reg (r := 0) (by decide), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subEaxImm32Effect]
    rw [readReg h 0 (by decide)]

theorem rule_cmp_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
    Certified (rex :: 0x3D :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpRaxImm32Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_rax_imm32_effect_step ip rex imm hrex
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_rax_imm32_effect_step ip rex imm hrex
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpRaxImm32Effect]
    rw [readReg h 0 (by decide)]

theorem rule_cmp_eax_imm32 (imm : BitVec 32) :
    Certified (0x3D :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpEaxImm32Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_eax_imm32_effect_step ip imm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_eax_imm32_effect_step ip imm
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpEaxImm32Effect]
    rw [readReg h 0 (by decide)]

theorem rule_add_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
    Certified (rex :: 0x05 :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addRaxImm32Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_rax_imm32_effect_step ip rex imm hrex
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_rax_imm32_effect_step ip rex imm hrex
  · exact fun _ _ => ⟨.reg (r := 0) (by decide), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addRaxImm32Effect]
    rw [readReg h 0 (by decide)]

theorem rule_add_eax_imm32 (imm : BitVec 32) :
    Certified (0x05 :: immBytes 32 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addEaxImm32Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_eax_imm32_effect_step ip imm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_eax_imm32_effect_step ip imm
  · exact fun _ _ => ⟨.reg (r := 0) (by decide), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addEaxImm32Effect]
    rw [readReg h 0 (by decide)]

end Harness.Proofs.ProcessSlotTransport.RegAlu
