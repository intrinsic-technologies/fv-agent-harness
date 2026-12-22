import Harness.Proofs.ProcessSlotRegLogicFlags
import Kernel.Proofs.RegLogic
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Proofs.Direct (pin pin_eq_pinned input BusCpu)
open Kernel.Proofs.Direct.UserStepBus
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

namespace RegLogic

variable {home : Window.Home} {live : Window.Present}
  {s : Virtual.Cpu home live} {u : BusCpu} {known next : Nat → Bool}

private theorem readGpr (h : RegAgree known s u) {n : Nat} (hi3 : BitVec 1) (low : BitVec 3) :
    (Operand.reg (n := n) (gprNumber 0 hi3 low)).read s =
    (Operand.reg (n := n) (gprNumber 0 hi3 low)).read u :=
  read h _ (gprNumber_zero_lt _ _)

private theorem readAcc (h : RegAgree known s u) {n : Nat} :
    (Operand.reg (n := n) 0).read s = (Operand.reg (n := n) 0).read u :=
  read h 0 (by decide)

private theorem readCL (h : RegAgree known s u) :
    (Operand.reg (n := 8) 1).read s = (Operand.reg (n := 8) 1).read u :=
  read h 1 (by decide)

private theorem Flags.andResult {n : Nat} (r : BitVec n) :
    Flags known (logicKnown known) (some (andFlags r)) (some (andFlags r)) :=
  Flags.logic r

private theorem Flags.orResult {n : Nat} (r : BitVec n) :
    Flags known (logicKnown known) (some (orFlags r)) (some (orFlags r)) :=
  Flags.logic r

private theorem Flags.xorResult {n : Nat} (r : BitVec n) :
    Flags known (logicKnown known) (some (xorFlags r)) (some (xorFlags r)) :=
  Flags.logic r

set_option maxHeartbeats 16000000 in
theorem paired {bytes : List UInt8}
    (h : RegAgree known s u) (enc : RegLogicEncoding known s bytes next) :
    Pair known next s u bytes := by
  cases enc with
  | and_al_imm8 imm =>
    refine ⟨_,_,(fun {_} {_} => and_al_imm8_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.and_al_imm8_effect_step s.RIP imm),?_⟩
    simp only [andAlImm8Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.andResult _)
  | and_eax_imm32 imm =>
    refine ⟨_,_,(fun {_} {_} => and_eax_imm32_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.and_eax_imm32_effect_step s.RIP imm),?_⟩
    simp only [andEaxImm32Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.andResult _)
  | and_r32_imm32 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r32_imm32_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r32_imm32_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [andR32Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r32_imm32_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r32_imm32_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [andR32Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [andR32Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [andR32Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r32_r32 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => and_r32_r32_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.and_r32_r32_effect_step s.RIP modrm hmod),?_⟩
    simp only [andR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r32_r32_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => and_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.and_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [andR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r64_imm32 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r64_imm32_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r64_imm32_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [andR64Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r64_imm8 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [andR64Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r64_r64 rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => and_r64_r64_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.and_r64_r64_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [andR64R64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r8_imm8 modrm imm hmod hreg hrm8 =>
    refine ⟨_,_,(fun {_} {_} => and_r8_imm8_effect_step s.RIP modrm imm hmod hreg hrm8),
      (fun {_} {_} => Lib.X86Proofs.and_r8_imm8_effect_step s.RIP modrm imm hmod hreg hrm8),?_⟩
    simp only [andR8Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r8_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => and_r8_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.and_r8_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [andR8Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r8_r8 modrm hmod hreg8 hrm8 =>
    refine ⟨_,_,(fun {_} {_} => and_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),
      (fun {_} {_} => Lib.X86Proofs.and_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),?_⟩
    simp only [andR8R8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_r8_r8_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => and_r8_r8_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.and_r8_r8_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [andR8R8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.andResult _)
  | and_rax_imm32 rex imm hrex =>
    refine ⟨_,_,(fun {_} {_} => and_rax_imm32_effect_step s.RIP rex imm hrex),
      (fun {_} {_} => Lib.X86Proofs.and_rax_imm32_effect_step s.RIP rex imm hrex),?_⟩
    simp only [andRaxImm32Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.andResult _)
  | bswap_r32 op hop =>
    refine ⟨_,_,(fun {_} {_} => bswap_r32_effect_step s.RIP op hop),
      (fun {_} {_} => Lib.X86Proofs.bswap_r32_effect_step s.RIP op hop),?_⟩
    simp only [bswapR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) .keep
  | bswap_r32_rex rex hrex op hop =>
    refine ⟨_,_,(fun {_} {_} => bswap_r32_rex_effect_step s.RIP rex hrex op hop),
      (fun {_} {_} => Lib.X86Proofs.bswap_r32_rex_effect_step s.RIP rex hrex op hop),?_⟩
    simp only [bswapR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) .keep
  | bt_r32_r32 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => bt_r32_r32_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.bt_r32_r32_effect_step s.RIP modrm hmod),?_⟩
    simp only [btR32R32Effect, readGpr h]
    exact noWrite (.bt h _ _)
  | bt_r64_r64 rex hrex modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => bt_r64_r64_effect_step s.RIP rex hrex modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.bt_r64_r64_effect_step s.RIP rex hrex modrm hmod),?_⟩
    simp only [btR64R64Effect, readGpr h]
    exact noWrite (.bt h _ _)
  | bts_r32_r32_rex rex hrex modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => bts_r32_r32_rex_effect_step s.RIP rex hrex modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.bts_r32_r32_rex_effect_step s.RIP rex hrex modrm hmod),?_⟩
    simp only [btsR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.bt h _ _)
  | not_r32 modrm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => not_r32_effect_step s.RIP modrm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.not_r32_effect_step s.RIP modrm hmod hreg),?_⟩
    simp only [notR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) .keep
  | not_r32_rex rex modrm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => not_r32_rex_effect_step s.RIP rex modrm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.not_r32_rex_effect_step s.RIP rex modrm hrex hmod hreg),?_⟩
    simp only [notR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) .keep
  | not_r64 rex modrm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => not_r64_effect_step s.RIP rex modrm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.not_r64_effect_step s.RIP rex modrm hrex hmod hreg),?_⟩
    simp only [notR64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) .keep
  | or_al_imm8 imm =>
    refine ⟨_,_,(fun {_} {_} => or_al_imm8_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.or_al_imm8_effect_step s.RIP imm),?_⟩
    simp only [orAlImm8Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.orResult _)
  | or_eax_imm32 imm =>
    refine ⟨_,_,(fun {_} {_} => or_eax_imm32_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.or_eax_imm32_effect_step s.RIP imm),?_⟩
    simp only [orEaxImm32Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.orResult _)
  | or_r16_r16 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => or_r16_r16_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.or_r16_r16_effect_step s.RIP modrm hmod),?_⟩
    simp only [orR16R16Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r32_imm32 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r32_imm32_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r32_imm32_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [orR32Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r32_imm32_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r32_imm32_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [orR32Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [orR32Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [orR32Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r32_r32 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => or_r32_r32_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.or_r32_r32_effect_step s.RIP modrm hmod),?_⟩
    simp only [orR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r32_r32_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => or_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.or_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [orR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r64_imm32 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r64_imm32_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r64_imm32_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [orR64Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r64_imm8 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [orR64Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r64_r64 rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => or_r64_r64_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.or_r64_r64_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [orR64R64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r8_imm8 modrm imm hmod hreg hrm8 =>
    refine ⟨_,_,(fun {_} {_} => or_r8_imm8_effect_step s.RIP modrm imm hmod hreg hrm8),
      (fun {_} {_} => Lib.X86Proofs.or_r8_imm8_effect_step s.RIP modrm imm hmod hreg hrm8),?_⟩
    simp only [orR8Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r8_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => or_r8_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.or_r8_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [orR8Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r8_r8 modrm hmod hreg8 hrm8 =>
    refine ⟨_,_,(fun {_} {_} => or_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),
      (fun {_} {_} => Lib.X86Proofs.or_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),?_⟩
    simp only [orR8R8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_r8_r8_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => or_r8_r8_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.or_r8_r8_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [orR8R8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.orResult _)
  | or_rax_imm32 rex imm hrex =>
    refine ⟨_,_,(fun {_} {_} => or_rax_imm32_effect_step s.RIP rex imm hrex),
      (fun {_} {_} => Lib.X86Proofs.or_rax_imm32_effect_step s.RIP rex imm hrex),?_⟩
    simp only [orRaxImm32Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.orResult _)
  | rol_r16_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => rol_r16_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.rol_r16_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [rolR16Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.rol h _ _)
  | rol_r16_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => rol_r16_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.rol_r16_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [rolR16Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.rol h _ _)
  | rol_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => rol_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.rol_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [rolR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.rol h _ _)
  | rol_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => rol_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.rol_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [rolR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.rol h _ _)
  | rol_r64_cl rex modrm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => rol_r64_cl_effect_step s.RIP rex modrm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.rol_r64_cl_effect_step s.RIP rex modrm hrex hmod hreg),?_⟩
    simp only [rolR64ClEffect, rolR64Effect, readGpr h, readCL h]
    exact writeReg (gprNumber_zero_lt _ _) (.rol h _ _)
  | sar_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => sar_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.sar_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [sarR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.sar h _ _)
  | sar_r64_imm8 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => sar_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.sar_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [sarR64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.sar h _ _)
  | sar_r8_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => sar_r8_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.sar_r8_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [sarR8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.sar h _ _)
  | shl_r32_cl modrm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shl_r32_cl_effect_step s.RIP modrm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shl_r32_cl_effect_step s.RIP modrm hmod hreg),?_⟩
    simp only [shlR32ClEffect, shlR32Effect, readGpr h, readCL h]
    exact writeReg (gprNumber_zero_lt _ _) (.shl h _ _)
  | shl_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shl_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shl_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [shlR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shl h _ _)
  | shl_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shl_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shl_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [shlR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shl h _ _)
  | shl_r64_cl rex modrm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shl_r64_cl_effect_step s.RIP rex modrm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shl_r64_cl_effect_step s.RIP rex modrm hrex hmod hreg),?_⟩
    simp only [shlR64ClEffect, shlR64Effect, readGpr h, readCL h]
    exact writeReg (gprNumber_zero_lt _ _) (.shl h _ _)
  | shl_r64_imm8 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shl_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shl_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [shlR64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shl h _ _)
  | shl_r8_imm8 modrm imm hmod hreg hrm8 =>
    refine ⟨_,_,(fun {_} {_} => shl_r8_imm8_effect_step s.RIP modrm imm hmod hreg hrm8),
      (fun {_} {_} => Lib.X86Proofs.shl_r8_imm8_effect_step s.RIP modrm imm hmod hreg hrm8),?_⟩
    simp only [shlR8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shl h _ _)
  | shr_r32_cl modrm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shr_r32_cl_effect_step s.RIP modrm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shr_r32_cl_effect_step s.RIP modrm hmod hreg),?_⟩
    simp only [shrR32ClEffect, shrR32Effect, readGpr h, readCL h]
    exact writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
  | shr_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shr_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shr_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [shrR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
  | shr_r32_imm8_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shr_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shr_r32_imm8_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [shrR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
  | shr_r32_one modrm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shr_r32_one_effect_step s.RIP modrm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shr_r32_one_effect_step s.RIP modrm hmod hreg),?_⟩
    simp only [shrR32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
  | shr_r64_imm8 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shr_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shr_r64_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [shrR64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
  | shr_r64_one rex modrm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => shr_r64_one_effect_step s.RIP rex modrm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.shr_r64_one_effect_step s.RIP rex modrm hrex hmod hreg),?_⟩
    simp only [shrR64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
  | test_al_imm8 imm =>
    refine ⟨_,_,(fun {_} {_} => test_al_imm8_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.test_al_imm8_effect_step s.RIP imm),?_⟩
    simp only [testAlImm8Effect, readAcc h]
    exact noWrite (.logic _)
  | test_eax_imm32 imm =>
    refine ⟨_,_,(fun {_} {_} => test_eax_imm32_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.test_eax_imm32_effect_step s.RIP imm),?_⟩
    simp only [testEaxImm32Effect, readAcc h]
    exact noWrite (.logic _)
  | test_r16_r16 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => test_r16_r16_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.test_r16_r16_effect_step s.RIP modrm hmod),?_⟩
    simp only [testR16R16Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r16_r16_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => test_r16_r16_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.test_r16_r16_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [testR16R16Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r32_imm32 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => test_r32_imm32_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.test_r32_imm32_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [testR32Imm32Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r32_r32 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => test_r32_r32_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.test_r32_r32_effect_step s.RIP modrm hmod),?_⟩
    simp only [testR32R32Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r32_r32_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => test_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.test_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [testR32R32Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r64_imm32 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => test_r64_imm32_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.test_r64_imm32_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [testR64Imm32Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r64_r64 rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => test_r64_r64_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.test_r64_r64_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [testR64R64Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r8_imm8 rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => test_r8_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.test_r8_imm8_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [testR8Imm8Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r8_imm8_low modrm imm hmod hreg hrm8 =>
    refine ⟨_,_,(fun {_} {_} => test_r8_imm8_low_effect_step s.RIP modrm imm hmod hreg hrm8),
      (fun {_} {_} => Lib.X86Proofs.test_r8_imm8_low_effect_step s.RIP modrm imm hmod hreg hrm8),?_⟩
    simp only [testR8Imm8LowEffect, readGpr h]
    exact noWrite (.logic _)
  | test_r8_r8 modrm hmod hreg8 hrm8 =>
    refine ⟨_,_,(fun {_} {_} => test_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),
      (fun {_} {_} => Lib.X86Proofs.test_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),?_⟩
    simp only [testR8R8Effect, readGpr h]
    exact noWrite (.logic _)
  | test_r8_r8_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => test_r8_r8_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.test_r8_r8_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [testR8R8Effect, readGpr h]
    exact noWrite (.logic _)
  | xor_eax_imm32 imm =>
    refine ⟨_,_,(fun {_} {_} => xor_eax_imm32_effect_step s.RIP imm),
      (fun {_} {_} => Lib.X86Proofs.xor_eax_imm32_effect_step s.RIP imm),?_⟩
    simp only [xorEaxImm32Effect, readAcc h]
    exact writeReg (d := 0) (by decide) (.xorResult _)
  | xor_r32_imm32 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => xor_r32_imm32_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.xor_r32_imm32_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [xorR32Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)
  | xor_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => xor_r32_imm32_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.xor_r32_imm32_rex_effect_step s.RIP rex modrm imm hrex hmod hreg),?_⟩
    simp only [xorR32Imm32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)
  | xor_r32_imm8 modrm imm hmod hreg =>
    refine ⟨_,_,(fun {_} {_} => xor_r32_imm8_effect_step s.RIP modrm imm hmod hreg),
      (fun {_} {_} => Lib.X86Proofs.xor_r32_imm8_effect_step s.RIP modrm imm hmod hreg),?_⟩
    simp only [xorR32Imm8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)
  | xor_r32_r32 modrm hmod =>
    refine ⟨_,_,(fun {_} {_} => xor_r32_r32_effect_step s.RIP modrm hmod),
      (fun {_} {_} => Lib.X86Proofs.xor_r32_r32_effect_step s.RIP modrm hmod),?_⟩
    simp only [xorR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)
  | xor_r32_r32_rex rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => xor_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.xor_r32_r32_rex_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [xorR32R32Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)
  | xor_r64_r64 rex modrm hrex hmod =>
    refine ⟨_,_,(fun {_} {_} => xor_r64_r64_effect_step s.RIP rex modrm hrex hmod),
      (fun {_} {_} => Lib.X86Proofs.xor_r64_r64_effect_step s.RIP rex modrm hrex hmod),?_⟩
    simp only [xorR64R64Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)
  | xor_r8_r8 modrm hmod hreg8 hrm8 =>
    refine ⟨_,_,(fun {_} {_} => xor_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),
      (fun {_} {_} => Lib.X86Proofs.xor_r8_r8_effect_step s.RIP modrm hmod hreg8 hrm8),?_⟩
    simp only [xorR8R8Effect, readGpr h]
    exact writeReg (gprNumber_zero_lt _ _) (.xorResult _)

end RegLogic

theorem regLogicSteps : RegLogicSteps := by
  intro home live guest w e sig b j p s t known next bytes enc boot cov user step event clear
    mapped ready agree code gstep
  let x := steppedWith e sig b j
  have h : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  exact RegLogic.simulate (guest := guest)
    (RegLogic.paired h enc)
    boot cov user step event clear mapped ready agree code gstep

theorem regLogicTransport : RegLogicTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨out,enc,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  obtain ⟨a,c,d,m,h⟩ := regLogicSteps (guest := guest) (sig := sig) (j := j) (p := p)
    (s := s) (t := t) enc boot cov user step event clear mapped ready agree code gstep
  exact ⟨a,c,d,m,h.mono le⟩

end Harness.Proofs.ProcessSlotTransport
