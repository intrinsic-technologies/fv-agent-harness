import Harness.Proofs.NetTrace
import Harness.Proofs.NetBytes
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

theorem op207699 (o : Ordinary r) (h : Reached r k root 0x207699) :
    Put r k root 0x20769c 10 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20769c
    (xor_r32_r32_rex_effect_step 0x207699 0x45 0xd2 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x207699 0x45 0xd2 (by decide) rfl)
    h.pc code207699 rfl rfl
  · refine put step o (by have z : reg t 10 = ((R r k 10).setWidth 32 ^^^ (R r k 10).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op20769c (o : Ordinary r) (h : Reached r k root 0x20769c) :
    Put r k root 0x2076a1 1 (0xe) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076a1
    (mov_r32_imm32_effect_step 0x20769c 0xb9 (by unfold MovImmOpcode; decide) 0xe)
    (mov_r32_imm32_effect_exact 0x20769c 0xb9 (by unfold MovImmOpcode; decide) 0xe)
    h.pc code20769c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2076a1 (o : Ordinary r) (h : Reached r k root 0x2076a1)
    {v : BitVec 8} (eq : R r k 6 + (R r k 1 <<< 0) + 0x0 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2076a5 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 1 <<< 0) + 0x0) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 1 <<< 0) + 0x0) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2076a5
    (movzx_r32_m8_effect_step_data 0x2076a1 0 (.sib 6 (some 1) 0 .none) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2076a1 0 (.sib 6 (some 1) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2076a1 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2076a5 (o : Ordinary r) (h : Reached r k root 0x2076a5) :
    Put r k root 0x2076a8 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076a8
    (shl_r32_imm8_effect_step 0x2076a5 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2076a5 0xe0 0x8 rfl rfl)
    h.pc code2076a5 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2076a8 (o : Ordinary r) (h : Reached r k root 0x2076a8) :
    Put r k root 0x2076ab 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076ab
    (add_r32_r32_rex_effect_step 0x2076a8 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2076a8 0x41 0xc2 (by decide) rfl)
    h.pc code2076a8 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076ab (o : Ordinary r) (h : Reached r k root 0x2076ab)
    {v : BitVec 8} (eq : R r k 6 + (R r k 1 <<< 0) + 0x1 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2076b0 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 1 <<< 0) + 0x1) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 1 <<< 0) + 0x1) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2076b0
    (movzx_r32_m8_effect_step_data 0x2076ab 0 (.sib 6 (some 1) 0 (.d8 0x1)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2076ab 0 (.sib 6 (some 1) 0 (.d8 0x1)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2076ab rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2076b0 (o : Ordinary r) (h : Reached r k root 0x2076b0) :
    Put r k root 0x2076b3 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076b3
    (add_r32_r32_rex_effect_step 0x2076b0 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2076b0 0x41 0xc2 (by decide) rfl)
    h.pc code2076b0 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076b3 (o : Ordinary r) (h : Reached r k root 0x2076b3) :
    Put r k root 0x2076b6 1 (((R r k 1).setWidth 32 + 0x2).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076b6
    (add_r32_imm8_effect_step 0x2076b3 0xc1 0x2 rfl rfl)
    (add_r32_imm8_effect_exact 0x2076b3 0xc1 0x2 rfl rfl)
    h.pc code2076b3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op2076b6 (o : Ordinary r) (h : Reached r k root 0x2076b6) :
    Keep r k root 0x2076b9 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 1).setWidth 32) (0x22) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076b9
    (cmp_r32_imm8_effect_step 0x2076b6 0xf9 0x22 rfl rfl)
    (cmp_r32_imm8_effect_exact 0x2076b6 0xf9 0x22 rfl rfl)
    h.pc code2076b6 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2076bb (o : Ordinary r) (h : Reached r k root 0x2076bb) :
    Put r k root 0x2076be 0 (((R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076be
    (mov_r32_r32_rex_effect_step 0x2076bb 0x44 0xd0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x2076bb 0x44 0xd0 (by decide) rfl)
    h.pc code2076bb rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2076be (o : Ordinary r) (h : Reached r k root 0x2076be) :
    Put r k root 0x2076c3 0 (((R r k 0).setWidth 32 &&& 0xffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076c3
    (and_eax_imm32_effect_step 0x2076be 0xffff)
    (and_eax_imm32_effect_exact 0x2076be 0xffff)
    h.pc code2076be rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2076c3 (o : Ordinary r) (h : Reached r k root 0x2076c3) :
    Put r k root 0x2076c7 10 (((R r k 10).setWidth 32 >>> 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076c7
    (shr_r32_imm8_rex_effect_step 0x2076c3 0x41 0xea 0x10 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x2076c3 0x41 0xea 0x10 (by decide) rfl rfl)
    h.pc code2076c3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076c7 (o : Ordinary r) (h : Reached r k root 0x2076c7) :
    Put r k root 0x2076ca 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076ca
    (add_r32_r32_rex_effect_step 0x2076c7 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2076c7 0x41 0xc2 (by decide) rfl)
    h.pc code2076c7 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076ca (o : Ordinary r) (h : Reached r k root 0x2076ca) :
    Put r k root 0x2076cd 0 (((R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076cd
    (mov_r32_r32_rex_effect_step 0x2076ca 0x44 0xd0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x2076ca 0x44 0xd0 (by decide) rfl)
    h.pc code2076ca rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2076cd (o : Ordinary r) (h : Reached r k root 0x2076cd) :
    Put r k root 0x2076d2 0 (((R r k 0).setWidth 32 &&& 0xffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076d2
    (and_eax_imm32_effect_step 0x2076cd 0xffff)
    (and_eax_imm32_effect_exact 0x2076cd 0xffff)
    h.pc code2076cd rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2076d2 (o : Ordinary r) (h : Reached r k root 0x2076d2) :
    Put r k root 0x2076d6 10 (((R r k 10).setWidth 32 >>> 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076d6
    (shr_r32_imm8_rex_effect_step 0x2076d2 0x41 0xea 0x10 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x2076d2 0x41 0xea 0x10 (by decide) rfl rfl)
    h.pc code2076d2 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076d6 (o : Ordinary r) (h : Reached r k root 0x2076d6) :
    Put r k root 0x2076d9 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076d9
    (add_r32_r32_rex_effect_step 0x2076d6 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2076d6 0x41 0xc2 (by decide) rfl)
    h.pc code2076d6 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076d9 (o : Ordinary r) (h : Reached r k root 0x2076d9) :
    Put r k root 0x2076dc 10 ((~~~((R r k 10).setWidth 32)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076dc
    (not_r32_rex_effect_step 0x2076d9 0x41 0xd2 (by decide) rfl rfl)
    (not_r32_rex_effect_exact 0x2076d9 0x41 0xd2 (by decide) rfl rfl)
    h.pc code2076d9 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem op2076dc (o : Ordinary r) (h : Reached r k root 0x2076dc) :
    Put r k root 0x2076e3 10 (((R r k 10).setWidth 32 &&& 0xffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076e3
    (and_r32_imm32_rex_effect_step 0x2076dc 0x41 0xe2 0xffff (by decide) rfl rfl)
    (and_r32_imm32_rex_effect_exact 0x2076dc 0x41 0xe2 0xffff (by decide) rfl rfl)
    h.pc code2076dc rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076e3 (o : Ordinary r) (h : Reached r k root 0x2076e3) :
    Put r k root 0x2076e6 8 (((R r k 8).setWidth 32 ||| (R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076e6
    (or_r32_r32_rex_effect_step 0x2076e3 0x45 0xd0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2076e3 0x45 0xd0 (by decide) rfl)
    h.pc code2076e3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2076e6 (o : Ordinary r) (h : Reached r k root 0x2076e6) :
    Put r k root 0x2076ea 10 (((R r k 11 + 0x6).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076ea
    (lea_r32_rex_effect_step 0x2076e6 0x45 (by decide) 2 (.base 11 (.d8 0x6)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x2076e6 0x45 (by decide) 2 (.base 11 (.d8 0x6)) (by decide) rfl rfl)
    h.pc code2076e6 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem op2076ea (o : Ordinary r) (h : Reached r k root 0x2076ea)
    {v : BitVec 8} (eq : R r k 6 + 0x1a = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2076ee 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1a) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1a) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2076ee
    (movzx_r32_m8_effect_step_data 0x2076ea 0 (.base 6 (.d8 0x1a)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2076ea 0 (.base 6 (.d8 0x1a)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2076ea rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2076ee (o : Ordinary r) (h : Reached r k root 0x2076ee) :
    Put r k root 0x2076f1 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076f1
    (shl_r32_imm8_effect_step 0x2076ee 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2076ee 0xe0 0x8 rfl rfl)
    h.pc code2076ee rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2076f1 (o : Ordinary r) (h : Reached r k root 0x2076f1)
    {v : BitVec 8} (eq : R r k 6 + 0x1b = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2076f5 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1b) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1b) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2076f5
    (movzx_r32_m8_effect_step_data 0x2076f1 1 (.base 6 (.d8 0x1b)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2076f1 1 (.base 6 (.d8 0x1b)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2076f1 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2076f5 (o : Ordinary r) (h : Reached r k root 0x2076f5) :
    Put r k root 0x2076f7 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076f7
    (or_r32_r32_effect_step 0x2076f5 0xc8 rfl)
    (or_r32_r32_effect_exact 0x2076f5 0xc8 rfl)
    h.pc code2076f5 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2076f7 (o : Ordinary r) (h : Reached r k root 0x2076f7) :
    Put r k root 0x2076fa 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2076fa
    (add_r32_r32_rex_effect_step 0x2076f7 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2076f7 0x41 0xc2 (by decide) rfl)
    h.pc code2076f7 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2076fa (o : Ordinary r) (h : Reached r k root 0x2076fa)
    {v : BitVec 8} (eq : R r k 6 + 0x1c = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2076fe 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1c) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1c) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2076fe
    (movzx_r32_m8_effect_step_data 0x2076fa 0 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2076fa 0 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2076fa rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2076fe (o : Ordinary r) (h : Reached r k root 0x2076fe) :
    Put r k root 0x207701 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207701
    (shl_r32_imm8_effect_step 0x2076fe 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2076fe 0xe0 0x8 rfl rfl)
    h.pc code2076fe rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207701 (o : Ordinary r) (h : Reached r k root 0x207701)
    {v : BitVec 8} (eq : R r k 6 + 0x1d = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207705 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1d) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1d) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207705
    (movzx_r32_m8_effect_step_data 0x207701 1 (.base 6 (.d8 0x1d)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207701 1 (.base 6 (.d8 0x1d)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207701 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207705 (o : Ordinary r) (h : Reached r k root 0x207705) :
    Put r k root 0x207707 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207707
    (or_r32_r32_effect_step 0x207705 0xc8 rfl)
    (or_r32_r32_effect_exact 0x207705 0xc8 rfl)
    h.pc code207705 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207707 (o : Ordinary r) (h : Reached r k root 0x207707) :
    Put r k root 0x20770a 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20770a
    (add_r32_r32_rex_effect_step 0x207707 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x207707 0x41 0xc2 (by decide) rfl)
    h.pc code207707 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op20770a (o : Ordinary r) (h : Reached r k root 0x20770a)
    {v : BitVec 8} (eq : R r k 6 + 0x1e = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20770e 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1e) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1e) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20770e
    (movzx_r32_m8_effect_step_data 0x20770a 0 (.base 6 (.d8 0x1e)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20770a 0 (.base 6 (.d8 0x1e)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20770a rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20770e (o : Ordinary r) (h : Reached r k root 0x20770e) :
    Put r k root 0x207711 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207711
    (shl_r32_imm8_effect_step 0x20770e 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20770e 0xe0 0x8 rfl rfl)
    h.pc code20770e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207711 (o : Ordinary r) (h : Reached r k root 0x207711)
    {v : BitVec 8} (eq : R r k 6 + 0x1f = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207715 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1f) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1f) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207715
    (movzx_r32_m8_effect_step_data 0x207711 1 (.base 6 (.d8 0x1f)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207711 1 (.base 6 (.d8 0x1f)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207711 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207715 (o : Ordinary r) (h : Reached r k root 0x207715) :
    Put r k root 0x207717 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207717
    (or_r32_r32_effect_step 0x207715 0xc8 rfl)
    (or_r32_r32_effect_exact 0x207715 0xc8 rfl)
    h.pc code207715 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207717 (o : Ordinary r) (h : Reached r k root 0x207717) :
    Put r k root 0x20771a 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20771a
    (add_r32_r32_rex_effect_step 0x207717 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x207717 0x41 0xc2 (by decide) rfl)
    h.pc code207717 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op20771a (o : Ordinary r) (h : Reached r k root 0x20771a)
    {v : BitVec 8} (eq : R r k 6 + 0x20 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20771e 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x20) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x20) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20771e
    (movzx_r32_m8_effect_step_data 0x20771a 0 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20771a 0 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20771a rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20771e (o : Ordinary r) (h : Reached r k root 0x20771e) :
    Put r k root 0x207721 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207721
    (shl_r32_imm8_effect_step 0x20771e 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20771e 0xe0 0x8 rfl rfl)
    h.pc code20771e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207721 (o : Ordinary r) (h : Reached r k root 0x207721)
    {v : BitVec 8} (eq : R r k 6 + 0x21 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207725 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x21) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x21) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207725
    (movzx_r32_m8_effect_step_data 0x207721 1 (.base 6 (.d8 0x21)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207721 1 (.base 6 (.d8 0x21)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207721 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207725 (o : Ordinary r) (h : Reached r k root 0x207725) :
    Put r k root 0x207727 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207727
    (or_r32_r32_effect_step 0x207725 0xc8 rfl)
    (or_r32_r32_effect_exact 0x207725 0xc8 rfl)
    h.pc code207725 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207727 (o : Ordinary r) (h : Reached r k root 0x207727) :
    Put r k root 0x20772a 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20772a
    (add_r32_r32_rex_effect_step 0x207727 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x207727 0x41 0xc2 (by decide) rfl)
    h.pc code207727 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op20772a (o : Ordinary r) (h : Reached r k root 0x20772a) :
    Put r k root 0x20772e 9 (((R r k 11 + 0x21).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20772e
    (lea_r32_rex_effect_step 0x20772a 0x45 (by decide) 1 (.base 11 (.d8 0x21)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x20772a 0x45 (by decide) 1 (.base 11 (.d8 0x21)) (by decide) rfl rfl)
    h.pc code20772a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op20772e (o : Ordinary r) (h : Reached r k root 0x20772e) :
    Put r k root 0x207734 11 (0x22) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207734
    (mov_r32_imm32_rex_effect_step 0x20772e 0x41 0xbb (by decide) (by unfold MovImmOpcode; decide) 0x22)
    (mov_r32_imm32_rex_effect_exact 0x20772e 0x41 0xbb (by decide) (by unfold MovImmOpcode; decide) 0x22)
    h.pc code20772e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op207734 (o : Ordinary r) (h : Reached r k root 0x207734) :
    Put r k root 0x207737 7 (((R r k 2 + 0xffffffffffffffff).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207737
    (lea_r32_effect_step 0x207734 7 (.base 2 (.d8 0xff)) (by decide) rfl rfl)
    (lea_r32_effect_exact 0x207734 7 (.base 2 (.d8 0xff)) (by decide) rfl rfl)
    h.pc code207734 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207737 (o : Ordinary r) (h : Reached r k root 0x207737) :
    Keep r k root 0x20773a ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 11).setWidth 32) ((R r k 7).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20773a
    (cmp_r32_r32_rex_effect_step 0x207737 0x41 0xfb (by decide) rfl)
    (cmp_r32_r32_rex_effect_exact 0x207737 0x41 0xfb (by decide) rfl)
    h.pc code207737 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op20773c (o : Ordinary r) (h : Reached r k root 0x20773c) :
    Put r k root 0x20773f 0 (((R r k 9 + 0x0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20773f
    (lea_r32_rex_effect_step 0x20773c 0x41 (by decide) 0 (.base 9 .none) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x20773c 0x41 (by decide) 0 (.base 9 .none) (by decide) rfl rfl)
    h.pc code20773c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20773f (o : Ordinary r) (h : Reached r k root 0x20773f) :
    Put r k root 0x207742 0 (((R r k 0).setWidth 32 - (R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207742
    (sub_r32_r32_rex_effect_step 0x20773f 0x44 0xd8 (by decide) rfl)
    (sub_r32_r32_rex_effect_exact 0x20773f 0x44 0xd8 (by decide) rfl)
    h.pc code20773f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207742 (o : Ordinary r) (h : Reached r k root 0x207742) :
    Put r k root 0x207745 0 (((R r k 0).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207745
    (shr_r32_imm8_effect_step 0x207742 0xe8 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207742 0xe8 0x1f rfl rfl)
    h.pc code207742 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207745 (o : Ordinary r) (h : Reached r k root 0x207745) :
    Put r k root 0x207748 0 (((R r k 0).setWidth 32 - 0x1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207748
    (sub_r32_imm8_effect_step 0x207745 0xe8 0x1 rfl rfl)
    (sub_r32_imm8_effect_exact 0x207745 0xe8 0x1 rfl rfl)
    h.pc code207745 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207748 (o : Ordinary r) (h : Reached r k root 0x207748)
    {v : BitVec 8} (eq : R r k 6 + (R r k 11 <<< 0) + 0x0 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20774d 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 11 <<< 0) + 0x0) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 11 <<< 0) + 0x0) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20774d
    (movzx_r32_m8_rex_effect_step_data 0x207748 0x42 (by decide) 1 (.sib 6 (some 11) 0 .none) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x207748 0x42 (by decide) 1 (.sib 6 (some 11) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207748 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20774d (o : Ordinary r) (h : Reached r k root 0x20774d) :
    Put r k root 0x20774f 0 (((R r k 0).setWidth 32 &&& (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20774f
    (and_r32_r32_effect_step 0x20774d 0xc8 rfl)
    (and_r32_r32_effect_exact 0x20774d 0xc8 rfl)
    h.pc code20774d rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20774f (o : Ordinary r) (h : Reached r k root 0x20774f) :
    Put r k root 0x207752 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207752
    (shl_r32_imm8_effect_step 0x20774f 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20774f 0xe0 0x8 rfl rfl)
    h.pc code20774f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207752 (o : Ordinary r) (h : Reached r k root 0x207752) :
    Put r k root 0x207755 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207755
    (add_r32_r32_rex_effect_step 0x207752 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x207752 0x41 0xc2 (by decide) rfl)
    h.pc code207752 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op207755 (o : Ordinary r) (h : Reached r k root 0x207755) :
    Put r k root 0x207759 0 (((R r k 9 + 0xffffffffffffffff).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207759
    (lea_r32_rex_effect_step 0x207755 0x41 (by decide) 0 (.base 9 (.d8 0xff)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x207755 0x41 (by decide) 0 (.base 9 (.d8 0xff)) (by decide) rfl rfl)
    h.pc code207755 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207759 (o : Ordinary r) (h : Reached r k root 0x207759) :
    Put r k root 0x20775c 0 (((R r k 0).setWidth 32 - (R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20775c
    (sub_r32_r32_rex_effect_step 0x207759 0x44 0xd8 (by decide) rfl)
    (sub_r32_r32_rex_effect_exact 0x207759 0x44 0xd8 (by decide) rfl)
    h.pc code207759 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20775c (o : Ordinary r) (h : Reached r k root 0x20775c) :
    Put r k root 0x20775f 0 (((R r k 0).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20775f
    (shr_r32_imm8_effect_step 0x20775c 0xe8 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x20775c 0xe8 0x1f rfl rfl)
    h.pc code20775c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20775f (o : Ordinary r) (h : Reached r k root 0x20775f) :
    Put r k root 0x207762 0 (((R r k 0).setWidth 32 - 0x1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207762
    (sub_r32_imm8_effect_step 0x20775f 0xe8 0x1 rfl rfl)
    (sub_r32_imm8_effect_exact 0x20775f 0xe8 0x1 rfl rfl)
    h.pc code20775f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207762 (o : Ordinary r) (h : Reached r k root 0x207762)
    {v : BitVec 8} (eq : R r k 6 + (R r k 11 <<< 0) + 0x1 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207768 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 11 <<< 0) + 0x1) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 11 <<< 0) + 0x1) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207768
    (movzx_r32_m8_rex_effect_step_data 0x207762 0x42 (by decide) 1 (.sib 6 (some 11) 0 (.d8 0x1)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x207762 0x42 (by decide) 1 (.sib 6 (some 11) 0 (.d8 0x1)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207762 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207768 (o : Ordinary r) (h : Reached r k root 0x207768) :
    Put r k root 0x20776a 0 (((R r k 0).setWidth 32 &&& (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20776a
    (and_r32_r32_effect_step 0x207768 0xc8 rfl)
    (and_r32_r32_effect_exact 0x207768 0xc8 rfl)
    h.pc code207768 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20776a (o : Ordinary r) (h : Reached r k root 0x20776a) :
    Put r k root 0x20776d 0 (((R r k 0).setWidth 32 <<< 0x0).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20776d
    (shl_r32_imm8_effect_step 0x20776a 0xe0 0x0 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20776a 0xe0 0x0 rfl rfl)
    h.pc code20776a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20776d (o : Ordinary r) (h : Reached r k root 0x20776d) :
    Put r k root 0x207770 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207770
    (add_r32_r32_rex_effect_step 0x20776d 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x20776d 0x41 0xc2 (by decide) rfl)
    h.pc code20776d rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op207770 (o : Ordinary r) (h : Reached r k root 0x207770) :
    Put r k root 0x207774 11 (((R r k 11).setWidth 32 + 0x2).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207774
    (add_r32_imm8_rex_effect_step 0x207770 0x41 0xc3 0x2 (by decide) rfl rfl)
    (add_r32_imm8_rex_effect_exact 0x207770 0x41 0xc3 0x2 (by decide) rfl rfl)
    h.pc code207770 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op207776 (o : Ordinary r) (h : Reached r k root 0x207776) :
    Keep r k root 0x207779 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 11).setWidth 32) ((R r k 2).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207779
    (cmp_r32_r32_rex_effect_step 0x207776 0x41 0xd3 (by decide) rfl)
    (cmp_r32_r32_rex_effect_exact 0x207776 0x41 0xd3 (by decide) rfl)
    h.pc code207776 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op20777b (o : Ordinary r) (h : Reached r k root 0x20777b) :
    Put r k root 0x20777e 0 (((R r k 9 + 0x0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20777e
    (lea_r32_rex_effect_step 0x20777b 0x41 (by decide) 0 (.base 9 .none) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x20777b 0x41 (by decide) 0 (.base 9 .none) (by decide) rfl rfl)
    h.pc code20777b rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20777e (o : Ordinary r) (h : Reached r k root 0x20777e) :
    Put r k root 0x207781 0 (((R r k 0).setWidth 32 - (R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207781
    (sub_r32_r32_rex_effect_step 0x20777e 0x44 0xd8 (by decide) rfl)
    (sub_r32_r32_rex_effect_exact 0x20777e 0x44 0xd8 (by decide) rfl)
    h.pc code20777e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207781 (o : Ordinary r) (h : Reached r k root 0x207781) :
    Put r k root 0x207784 0 (((R r k 0).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207784
    (shr_r32_imm8_effect_step 0x207781 0xe8 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207781 0xe8 0x1f rfl rfl)
    h.pc code207781 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207784 (o : Ordinary r) (h : Reached r k root 0x207784) :
    Put r k root 0x207787 0 (((R r k 0).setWidth 32 - 0x1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207787
    (sub_r32_imm8_effect_step 0x207784 0xe8 0x1 rfl rfl)
    (sub_r32_imm8_effect_exact 0x207784 0xe8 0x1 rfl rfl)
    h.pc code207784 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207787 (o : Ordinary r) (h : Reached r k root 0x207787)
    {v : BitVec 8} (eq : R r k 6 + (R r k 11 <<< 0) + 0x0 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20778c 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 11 <<< 0) + 0x0) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 11 <<< 0) + 0x0) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20778c
    (movzx_r32_m8_rex_effect_step_data 0x207787 0x42 (by decide) 1 (.sib 6 (some 11) 0 .none) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x207787 0x42 (by decide) 1 (.sib 6 (some 11) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207787 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20778c (o : Ordinary r) (h : Reached r k root 0x20778c) :
    Put r k root 0x20778e 0 (((R r k 0).setWidth 32 &&& (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20778e
    (and_r32_r32_effect_step 0x20778c 0xc8 rfl)
    (and_r32_r32_effect_exact 0x20778c 0xc8 rfl)
    h.pc code20778c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20778e (o : Ordinary r) (h : Reached r k root 0x20778e) :
    Put r k root 0x207791 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207791
    (shl_r32_imm8_effect_step 0x20778e 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20778e 0xe0 0x8 rfl rfl)
    h.pc code20778e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207791 (o : Ordinary r) (h : Reached r k root 0x207791) :
    Put r k root 0x207794 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207794
    (add_r32_r32_rex_effect_step 0x207791 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x207791 0x41 0xc2 (by decide) rfl)
    h.pc code207791 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op207794 (o : Ordinary r) (h : Reached r k root 0x207794) :
    Put r k root 0x207797 0 (((R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207797
    (mov_r32_r32_rex_effect_step 0x207794 0x44 0xd0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x207794 0x44 0xd0 (by decide) rfl)
    h.pc code207794 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207797 (o : Ordinary r) (h : Reached r k root 0x207797) :
    Put r k root 0x20779c 0 (((R r k 0).setWidth 32 &&& 0xffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20779c
    (and_eax_imm32_effect_step 0x207797 0xffff)
    (and_eax_imm32_effect_exact 0x207797 0xffff)
    h.pc code207797 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20779c (o : Ordinary r) (h : Reached r k root 0x20779c) :
    Put r k root 0x2077a0 10 (((R r k 10).setWidth 32 >>> 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077a0
    (shr_r32_imm8_rex_effect_step 0x20779c 0x41 0xea 0x10 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x20779c 0x41 0xea 0x10 (by decide) rfl rfl)
    h.pc code20779c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2077a0 (o : Ordinary r) (h : Reached r k root 0x2077a0) :
    Put r k root 0x2077a3 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077a3
    (add_r32_r32_rex_effect_step 0x2077a0 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2077a0 0x41 0xc2 (by decide) rfl)
    h.pc code2077a0 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2077a3 (o : Ordinary r) (h : Reached r k root 0x2077a3) :
    Put r k root 0x2077a6 0 (((R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077a6
    (mov_r32_r32_rex_effect_step 0x2077a3 0x44 0xd0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x2077a3 0x44 0xd0 (by decide) rfl)
    h.pc code2077a3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2077a6 (o : Ordinary r) (h : Reached r k root 0x2077a6) :
    Put r k root 0x2077ab 0 (((R r k 0).setWidth 32 &&& 0xffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077ab
    (and_eax_imm32_effect_step 0x2077a6 0xffff)
    (and_eax_imm32_effect_exact 0x2077a6 0xffff)
    h.pc code2077a6 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2077ab (o : Ordinary r) (h : Reached r k root 0x2077ab) :
    Put r k root 0x2077af 10 (((R r k 10).setWidth 32 >>> 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077af
    (shr_r32_imm8_rex_effect_step 0x2077ab 0x41 0xea 0x10 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x2077ab 0x41 0xea 0x10 (by decide) rfl rfl)
    h.pc code2077ab rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2077af (o : Ordinary r) (h : Reached r k root 0x2077af) :
    Put r k root 0x2077b2 10 (((R r k 10).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077b2
    (add_r32_r32_rex_effect_step 0x2077af 0x41 0xc2 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2077af 0x41 0xc2 (by decide) rfl)
    h.pc code2077af rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2077b2 (o : Ordinary r) (h : Reached r k root 0x2077b2) :
    Put r k root 0x2077b5 10 ((~~~((R r k 10).setWidth 32)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077b5
    (not_r32_rex_effect_step 0x2077b2 0x41 0xd2 (by decide) rfl rfl)
    (not_r32_rex_effect_exact 0x2077b2 0x41 0xd2 (by decide) rfl rfl)
    h.pc code2077b2 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem op2077b5 (o : Ordinary r) (h : Reached r k root 0x2077b5) :
    Put r k root 0x2077bc 10 (((R r k 10).setWidth 32 &&& 0xffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077bc
    (and_r32_imm32_rex_effect_step 0x2077b5 0x41 0xe2 0xffff (by decide) rfl rfl)
    (and_r32_imm32_rex_effect_exact 0x2077b5 0x41 0xe2 0xffff (by decide) rfl rfl)
    h.pc code2077b5 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2077bc (o : Ordinary r) (h : Reached r k root 0x2077bc) :
    Put r k root 0x2077bf 8 (((R r k 8).setWidth 32 ||| (R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077bf
    (or_r32_r32_rex_effect_step 0x2077bc 0x45 0xd0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2077bc 0x45 0xd0 (by decide) rfl)
    h.pc code2077bc rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2077bf (o : Ordinary r) (h : Reached r k root 0x2077bf) :
    Put r k root 0x2077c1 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077c1
    (xor_r32_r32_effect_step 0x2077bf 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2077bf 0xc0 rfl)
    h.pc code2077bf rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2077c1 (o : Ordinary r) (h : Reached r k root 0x2077c1) :
    Keep r k root 0x2077c4 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 8).setWidth 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077c4
    (test_r32_r32_rex_effect_step 0x2077c1 0x45 0xc0 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x2077c1 0x45 0xc0 (by decide) rfl)
    h.pc code2077c1 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 8).setWidth 32 &&& (R r k 8).setWidth 32) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op2077c4 (o : Ordinary r) (h : Reached r k root 0x2077c4) :
    Put r k root 0x2077c7 0 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077c7
    (setcc_r8_effect_step 0x2077c4 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x2077c4 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code2077c4 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2077c7 (o : Ordinary r) (h : Reached r k root 0x2077c7) :
    Put r k root 0x2077c9 1 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077c9
    (xor_r32_r32_effect_step 0x2077c7 0xc9 rfl)
    (xor_r32_r32_effect_exact 0x2077c7 0xc9 rfl)
    h.pc code2077c7 rfl rfl
  · refine put step o (by have z : reg t 1 = ((R r k 1).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op2077c9 (o : Ordinary r) (h : Reached r k root 0x2077c9) :
    Put r k root 0x2077cc 8 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077cc
    (xor_r32_r32_rex_effect_step 0x2077c9 0x45 0xc0 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x2077c9 0x45 0xc0 (by decide) rfl)
    h.pc code2077c9 rfl rfl
  · refine put step o (by have z : reg t 8 = ((R r k 8).setWidth 32 ^^^ (R r k 8).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2077cc (o : Ordinary r) (h : Reached r k root 0x2077cc) :
    Put r k root 0x2077cf 9 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077cf
    (xor_r32_r32_rex_effect_step 0x2077cc 0x45 0xc9 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x2077cc 0x45 0xc9 (by decide) rfl)
    h.pc code2077cc rfl rfl
  · refine put step o (by have z : reg t 9 = ((R r k 9).setWidth 32 ^^^ (R r k 9).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op2077cf (o : Ordinary r) (h : Reached r k root 0x2077cf) :
    Put r k root 0x2077d2 10 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077d2
    (xor_r32_r32_rex_effect_step 0x2077cf 0x45 0xd2 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x2077cf 0x45 0xd2 (by decide) rfl)
    h.pc code2077cf rfl rfl
  · refine put step o (by have z : reg t 10 = ((R r k 10).setWidth 32 ^^^ (R r k 10).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2077d3 (o : Ordinary r) (h : Reached r k root 0x2077d3) :
    Put r k root 0x2077d5 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077d5
    (xor_r32_r32_effect_step 0x2077d3 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2077d3 0xc0 rfl)
    h.pc code2077d3 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

end Net
end JobChannel.HTTPS.Agent.Low
