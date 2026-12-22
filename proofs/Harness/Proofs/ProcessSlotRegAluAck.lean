import Harness.Proofs.ProcessSlotRegAluStep
import Kernel.Proofs.UserStepBusRegAlu

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.RegAlu
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct.UserStepBus

theorem sub32 (modrm : UInt8) (hm : modrmMod modrm = 3) :
    Certified [0x29, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR32R32Effect ip 2 (gprNumber 0 0 (modrmRm modrm))
    (gprNumber 0 0 (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r32_r32_effect_step ip modrm hm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r32_r32_effect_step ip modrm hm
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem sub64 (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3) :
    Certified [rex, 0x29, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => subR64R64Effect ip (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact sub_r64_r64_effect_step ip rex modrm hr hm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.sub_r64_r64_effect_step ip rex modrm hr hm
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [subR64R64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem cmp32 (modrm : UInt8) (hm : modrmMod modrm = 3) :
    Certified [0x39, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR32R32Effect ip 2 (gprNumber 0 0 (modrmRm modrm))
    (gprNumber 0 0 (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r32_r32_effect_step ip modrm hm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r32_r32_effect_step ip modrm hm
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR32R32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

end Harness.Proofs.ProcessSlotTransport.RegAlu
