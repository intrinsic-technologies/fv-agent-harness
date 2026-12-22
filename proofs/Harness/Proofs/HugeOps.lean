import Harness.Proofs.DeviceRegisterStep
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.VmClock
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Harness.Spec.Runtime
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess

variable {p root : Word} {r : KernelRun} {k : Nat}

theorem hugeAddImm (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 32) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (hg : modrmReg modrm = 0) (part : Slice p (rex :: 0x81 :: modrm :: immBytes 32 imm)) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p+7) d (reg (stage r k) d + imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+7)
    (add_r64_imm32_effect_step p rex modrm imm hr hm hg)
    (add_r64_imm32_effect_exact p rex modrm imm hr hm hg) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl

theorem hugeMov32 (o : Ordinary r) (h : Reached r k root p) (op : UInt8)
    (hop : MovImmOpcode op) (imm : BitVec 32) (part : Slice p (op :: immBytes 32 imm)) :
    Changed r k root (p+5) (gprNumber 0 0 (opcodeReg op)) (imm.setWidth 64) ∧
      StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS = StatusFlags.ofRFLAGS (stage r k).RFLAGS := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+5)
    (mov_r32_imm32_effect_step p op hop imm)
    (mov_r32_imm32_effect_exact p op hop imm) h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem hugeShl (o : Ordinary r) (h : Reached r k root p) (rex modrm imm : UInt8)
    (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3) (hg : modrmReg modrm = 4)
    (part : Slice p [rex,0xc1,modrm,imm]) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p+4) d (reg (stage r k) d <<< shiftCount 64 imm.toBitVec) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (shl_r64_imm8_effect_step p rex modrm imm hr hm hg)
    (shl_r64_imm8_effect_exact p rex modrm imm hr hm hg) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl

theorem hugeSlotProduct (o : Ordinary r) (h : Reached r k root p)
    (modrm : UInt8) (hm : modrmMod modrm = 3)
    (part : Slice p [0x69,modrm,0x09,0xee,0x23,0xb8]) :
    let src := (reg (stage r k) (gprNumber 0 0 (modrmRm modrm))).setWidth 32
    Changed r k root (p+6) (gprNumber 0 0 (modrmReg modrm))
      ((BitVec.ofInt 32 (src.toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+6)
    (imul_r32_r32_imm32_effect_step p modrm hm 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact p modrm hm 0xb823ee09) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl

theorem hugeAdd (o : Ordinary r) (h : Reached r k root p)
    (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x01,modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Changed r k root (p+3) dst (reg (stage r k) dst + reg (stage r k) src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p rex modrm hr hm)
    (add_r64_r64_effect_exact p rex modrm hr hm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl
theorem hugeCmov (o : Ordinary r) (h : Reached r k root p)
    (cond : BitVec 4) (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x0f,cmovOpcode cond,modrm]) :
    let dst := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    let src := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p+4) dst (if condHolds cond (StatusFlags.ofRFLAGS (stage r k).RFLAGS) then reg (stage r k) src else reg (stage r k) dst) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p cond rex hr modrm hm (condHolds cond (StatusFlags.ofRFLAGS (stage r k).RFLAGS)))
    (cmov_r64_r64_effect_exact p cond rex hr modrm hm (condHolds cond (StatusFlags.ofRFLAGS (stage r k).RFLAGS))) ⟨h.pc,rfl⟩ part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low.VmClock
