import Harness.Proofs.ProcessSlotRegAluStep
import Kernel.Proofs.UserStepBusRegAluExtra

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport.RegAlu
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct.UserStepBus

theorem rule_inc_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified [rex, 0xFF, modrm] true := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => incR64Effect ip (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact inc_r64_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.inc_r64_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [incR64Effect, incSpec]
    rw [readReg h _ (gprNumber_zero_lt _ _)]
    cases hc : known 0 with
    | false => simp only [shared,hc]; rfl
    | true =>
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],hc⟩
      rw [cf]

theorem rule_inc_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified [0xFF, modrm] true := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => incR32Effect ip 2 (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact inc_r32_effect_step ip modrm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.inc_r32_effect_step ip modrm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [incR32Effect, incSpec]
    rw [readReg h _ (gprNumber_zero_lt _ _)]
    cases hc : known 0 with
    | false => simp only [shared,hc]; rfl
    | true =>
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],hc⟩
      rw [cf]

theorem rule_inc_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified [rex, 0xFF, modrm] true := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => incR32Effect ip 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact inc_r32_rex_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.inc_r32_rex_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [incR32Effect, incSpec]
    rw [readReg h _ (gprNumber_zero_lt _ _)]
    cases hc : known 0 with
    | false => simp only [shared,hc]; rfl
    | true =>
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],hc⟩
      rw [cf]

theorem rule_dec_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
    Certified [rex, 0xFF, modrm] true := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => decR64Effect ip (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact dec_r64_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.dec_r64_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [decR64Effect, decSpec]
    rw [readReg h _ (gprNumber_zero_lt _ _)]
    cases hc : known 0 with
    | false => simp only [shared,hc]; rfl
    | true =>
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],hc⟩
      rw [cf]

theorem rule_dec_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
    Certified [0xFF, modrm] true := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => decR32Effect ip 2 (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact dec_r32_effect_step ip modrm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.dec_r32_effect_step ip modrm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [decR32Effect, decSpec]
    rw [readReg h _ (gprNumber_zero_lt _ _)]
    cases hc : known 0 with
    | false => simp only [shared,hc]; rfl
    | true =>
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],hc⟩
      rw [cf]

theorem rule_dec_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
    Certified [rex, 0xFF, modrm] true := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => decR32Effect ip 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact dec_r32_rex_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.dec_r32_rex_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [decR32Effect, decSpec]
    rw [readReg h _ (gprNumber_zero_lt _ _)]
    cases hc : known 0 with
    | false => simp only [shared,hc]; rfl
    | true =>
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],hc⟩
      rw [cf]

theorem rule_neg_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
    Certified [rex, 0xF7, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => negR64Effect ip (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact neg_r64_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.neg_r64_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [negR64Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_neg_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
    Certified [0xF7, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => negR32Effect ip 2 (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact neg_r32_effect_step ip modrm hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.neg_r32_effect_step ip modrm hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [negR32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_neg_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
    Certified [rex, 0xF7, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => negR32Effect ip 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact neg_r32_rex_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.neg_r32_rex_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [negR32Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3)
    (hreg8 : (modrmReg modrm).toNat < 4) (hrm8 : (modrmRm modrm).toNat < 4) :
    Certified [0x38, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR8R8Effect ip 2
      (gprNumber 0 0 (modrmRm modrm)) (gprNumber 0 0 (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r8_r8_effect_step ip modrm hmod hreg8 hrm8
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r8_r8_effect_step ip modrm hmod hreg8 hrm8
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR8R8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r8_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) :
    Certified [rex, 0x38, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR8R8Effect ip 3
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r8_r8_rex_effect_step ip rex modrm hrex hmod
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r8_r8_rex_effect_step ip rex modrm hrex hmod
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR8R8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_neg_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hrm8 : (modrmRm modrm).toNat < 4) :
    Certified [0xF6, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => negR8Effect ip 2 (gprNumber 0 0 (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact neg_r8_effect_step ip modrm hmod hreg hrm8
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.neg_r8_effect_step ip modrm hmod hreg hrm8
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [negR8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_neg_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
    Certified [rex, 0xF6, modrm] false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => negR8Effect ip 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)), ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact neg_r8_rex_effect_step ip rex modrm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.neg_r8_rex_effect_step ip rex modrm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [negR8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r8_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 7) (hrm8 : (modrmRm modrm).toNat < 4) :
    Certified (0x80 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR8Imm8Effect ip 3 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r8_imm8_effect_step ip modrm imm hmod hreg hrm8
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r8_imm8_effect_step ip modrm imm hmod hreg hrm8
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR8Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_r8_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
    Certified (rex :: 0x80 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpR8Imm8Effect ip 4
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_r8_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_r8_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpR8Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r8_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) (hrm8 : (modrmRm modrm).toNat < 4) :
    Certified (0x80 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR8Imm8Effect ip 3 (gprNumber 0 0 (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r8_imm8_effect_step ip modrm imm hmod hreg hrm8
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r8_imm8_effect_step ip modrm imm hmod hreg hrm8
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR8Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_add_r8_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
    Certified (rex :: 0x80 :: modrm :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => addR8Imm8Effect ip 4
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact add_r8_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.add_r8_imm8_rex_effect_step ip rex modrm imm hrex hmod hreg
  · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [addR8Imm8Effect]
    rw [readReg h _ (gprNumber_zero_lt _ _), readReg h _ (gprNumber_zero_lt _ _)]

theorem rule_cmp_al_imm8 (imm : BitVec 8) :
    Certified (0x3C :: immBytes 8 imm) false := by
  refine ⟨fun {τ} [PhysicalMemory τ] ip => cmpAlImm8Effect ip imm, ?_⟩
  constructor
  · intro σ m b tr ev mm ip
    exact cmp_al_imm8_effect_step ip imm
  · intro σ m b tr ev mm ip
    exact Lib.X86Proofs.cmp_al_imm8_effect_step ip imm
  · exact fun _ _ => ⟨.cmp, _, rfl⟩
  · intro σ τ m n known s u ip h _
    dsimp only [cmpAlImm8Effect]
    rw [readReg h 0 (by decide)]

end Harness.Proofs.ProcessSlotTransport.RegAlu
