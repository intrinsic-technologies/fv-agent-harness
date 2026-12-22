import Harness.Proofs.PipeEndpoints
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}

variable {d : Harness.Pipe} {wr : Bool}
def site (wr : Bool) (x y : Word) := if wr then y else x

theorem exactFlags {x y : StatusFlags}
    (h : (StatusFlagsOutcome.ofStatusFlags x).Allows y) : y = x := by
  cases x; cases y
  exact StatusFlags.mk.injEq .. |>.mpr h

theorem cond8 (o : Ordinary r) (h : Reached r k root p)
    (id : BitVec 4) (d : BitVec 8) (take : Bool) (cond : cc (stage r k) id = take)
    (part : Slice p (jccOpcode8 id :: immBytes 8 d))
    (low : (branchTarget p 2 (d.signExtend 64)).toNat < 2^32) :
    Retained r k root (if take then branchTarget p 2 (d.signExtend 64) else p+2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (if take then branchTarget p 2 (d.signExtend 64) else p+2)
    (jcc_rel8_effect_step p id d)
    (jcc_rel8_effect_exact p id d)
    ⟨h.pc,fun _ => low⟩ part rfl (by rw [←cond]; rfl)
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp [jccEffect]) rfl)

theorem cond32 (o : Ordinary r) (h : Reached r k root p)
    (id : BitVec 4) (d : BitVec 32) (take : Bool) (cond : cc (stage r k) id = take)
    (part : Slice p (0x0f :: jccOpcode32 id :: immBytes 32 d))
    (low : (branchTarget p 6 (d.signExtend 64)).toNat < 2^32) :
    Retained r k root (if take then branchTarget p 6 (d.signExtend 64) else p+6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (if take then branchTarget p 6 (d.signExtend 64) else p+6)
    (jcc_rel32_effect_step p id d)
    (jcc_rel32_effect_exact p id d)
    ⟨h.pc,fun _ => low⟩ part rfl (by rw [←cond]; rfl)
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp [jccEffect]) rfl)

theorem compareFd (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x83,0xfe,0x1f]) :
    Retained r k root (p+4) ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) 31 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmp_r64_imm8_effect_step p 0x48 0xfe 31 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact p 0x48 0xfe 31 (by decide) rfl rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem bias (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x44,0x8d,0x86,0x7f,0xff,0xff,0xff]) :
    Changed r k root (p+7) 8 ((leaSpec 32 (reg (stage r k) 6 + (0xffffff7f#32).signExtend 64)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (lea_r32_rex_effect_step p 0x44 (by decide) 0 (.base 6 (.d32 0xffffff7f)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact p 0x44 (by decide) 0 (.base 6 (.d32 0xffffff7f)) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem compareIndex (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x66,0x41,0x83,0xf8,0x80]) :
    Retained r k root (p+5) ∧
    flags (stage r (k+1)) = cmpSpec ((reg (stage r k) 8).setWidth 16) 0xff80 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+5)
    (cmp_r16_imm8_rex_effect_step p 0x41 0xf8 0x80 (by decide) rfl rfl)
    (cmp_r16_imm8_rex_effect_exact p 0x41 0xf8 0x80 (by decide) rfl rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem decIndex (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0xff,0xce]) :
    Changed r k root (p+2) 6 ((lo (stage r k) 6 - 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+2)
    (dec_r32_effect_step p 0xce rfl rfl)
    (dec_r32_effect_exact p 0xce rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem triple (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x8d,0x04,0x76]) :
    Changed r k root (p+4) 0 (reg (stage r k) 6 + (reg (stage r k) 6 <<< 1) + 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (lea_r64_effect_step p 0x48 (by decide) 0 (.sib 6 (some 6) 1 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact p 0x48 (by decide) 0 (.sib 6 (some 6) 1 .none) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem fdMark (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x40,0xb6,0x01]) :
    Changed r k root (p+3) 6 (mergeGPR 8 1 (reg (stage r k) 6)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r8_imm8_rex_effect_step p 0x40 (by decide) 0xb6 (by decide) 1)
    (mov_r8_imm8_rex_effect_exact p 0x40 (by decide) 0xb6 (by decide) 1)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem clearResult (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x31,0xc0]) :
    Changed r k root (p+2) 0 ((lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+2)
    (xor_r32_r32_effect_step p 0xc0 rfl)
    (xor_r32_r32_effect_exact p 0xc0 rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem compareSize (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x81,0xf9,0x00,0x10,0x00,0x00]) :
    Retained r k root (p+7) ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 1) 4096 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (cmp_r64_imm32_effect_step p 0x48 0xf9 4096 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact p 0x48 0xf9 4096 (by decide) rfl rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem maxSize (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0xbb,0x00,0x10,0x00,0x00]) :
    Changed r k root (p+5) 3 4096 ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+5)
    (mov_r32_imm32_effect_step p 0xbb (by unfold MovImmOpcode; decide) 4096)
    (mov_r32_imm32_effect_exact p 0xbb (by unfold MovImmOpcode; decide) 4096)
    h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,by
    rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem capSize (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x0f,0x42,0xd9]) :
    Changed r k root (p+4) 3 (if cc (stage r k) 2 then reg (stage r k) 1 else reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 2 0x48 (by decide) 0xd9 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact p 2 0x48 (by decide) 0xd9 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem minSize (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x0f,0x42,0xd8]) :
    Changed r k root (p+4) 3 (if cc (stage r k) 2 then reg (stage r k) 0 else reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 2 0x48 (by decide) 0xd8 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact p 2 0x48 (by decide) 0xd8 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
