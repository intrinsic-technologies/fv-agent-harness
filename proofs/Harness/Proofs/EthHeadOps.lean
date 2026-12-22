import Harness.Proofs.NetTrace
import Harness.Proofs.NetBytes
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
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

theorem op206520 (o : Ordinary r) (h : Reached r k root 0x206520) :
    Put r k root 0x206527 0 (R r k 2 + 0xfffffffffffffa15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206527
    (lea_r64_effect_step 0x206520 0x48 (by decide) 0 (.base 2 (.d32 0xfffffa15)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x206520 0x48 (by decide) 0 (.base 2 (.d32 0xfffffa15)) (by decide) rfl rfl)
    h.pc code206520 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206527 (o : Ordinary r) (h : Reached r k root 0x206527) :
    Keep r k root 0x20652d ∧
    flags (stage r (k+1)) = cmpSpec (R r k 0) (0xfffffffffffffa4b) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20652d
    (cmp_rax_imm32_effect_step 0x206527 0x48 0xfffffa4b (by decide))
    (cmp_rax_imm32_effect_exact 0x206527 0x48 0xfffffa4b (by decide))
    h.pc code206527 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206533 (o : Ordinary r) (h : Reached r k root 0x206533)
    {v : BitVec 8} (eq : R r k 6 + 0x0 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206536 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x0) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x0) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206536
    (movzx_r32_m8_effect_step_data 0x206533 0 (.base 6 .none) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x206533 0 (.base 6 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206533 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206536 (o : Ordinary r) (h : Reached r k root 0x206536)
    {v : BitVec 8} (eq : R r k 7 + 0x0 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x206538 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 8) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x0) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x0) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206538
    (cmp_r8_m8_effect_step_data 0x206536 0 (by decide) (.base 7 .none) (by decide) rfl rfl)
    (cmp_r8_m8_effect_exact_data 0x206536 0 (by decide) (.base 7 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206536 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 0).setWidth 8) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op20653e (o : Ordinary r) (h : Reached r k root 0x20653e) :
    Put r k root 0x206545 0 (0xffffffffffffffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206545
    (mov_r64_imm32_effect_step 0x20653e 0x48 0xc0 (by decide) rfl rfl 0xffffffff)
    (mov_r64_imm32_effect_exact 0x20653e 0x48 0xc0 (by decide) rfl rfl 0xffffffff)
    h.pc code20653e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206550 (o : Ordinary r) (h : Reached r k root 0x206550) :
    Keep r k root 0x206554 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 0) (0x4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206554
    (cmp_r64_imm8_effect_step 0x206550 0x48 0xf8 0x4 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x206550 0x48 0xf8 0x4 (by decide) rfl rfl)
    h.pc code206550 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206556 (o : Ordinary r) (h : Reached r k root 0x206556)
    {v : BitVec 8} (eq : R r k 6 + (R r k 0 <<< 0) + 0x2 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20655c 8 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 0 <<< 0) + 0x2) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 0 <<< 0) + 0x2) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20655c
    (movzx_r32_m8_rex_effect_step_data 0x206556 0x44 (by decide) 0 (.sib 6 (some 0) 0 (.d8 0x2)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x206556 0x44 (by decide) 0 (.sib 6 (some 0) 0 (.d8 0x2)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206556 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op20655c (o : Ordinary r) (h : Reached r k root 0x20655c) :
    Put r k root 0x206560 1 (R r k 0 + 0x1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206560
    (lea_r64_effect_step 0x20655c 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20655c 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) rfl rfl)
    h.pc code20655c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op206560 (o : Ordinary r) (h : Reached r k root 0x206560)
    {v : BitVec 8} (eq : R r k 7 + (R r k 0 <<< 0) + 0x2 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x206565 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 8).setWidth 8) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x2) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x2) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206565
    (cmp_r8_m8_rex_effect_step_data 0x206560 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x2)) (by decide) rfl rfl)
    (cmp_r8_m8_rex_effect_exact_data 0x206560 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x2)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206560 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 8).setWidth 8) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op206565 (o : Ordinary r) (h : Reached r k root 0x206565) :
    Put r k root 0x206568 0 (R r k 1) ∧
    cc (stage r (k+1)) 4 = cc (stage r k) 4 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206568
    (mov_r64_r64_effect_step 0x206565 0x48 0xc8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x206565 0x48 0xc8 (by decide) rfl)
    h.pc code206565 rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op20656a (o : Ordinary r) (h : Reached r k root 0x20656a) :
    Keep r k root 0x20656e ∧
    flags (stage r (k+1)) = cmpSpec (R r k 1) (0x5) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20656e
    (cmp_r64_imm8_effect_step 0x20656a 0x48 0xf9 0x5 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x20656a 0x48 0xf9 0x5 (by decide) rfl rfl)
    h.pc code20656a rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206574 (o : Ordinary r) (h : Reached r k root 0x206574)
    {v : BitVec 8} (eq : R r k 6 + 0x6 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206578 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x6) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x6) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206578
    (movzx_r32_m8_effect_step_data 0x206574 0 (.base 6 (.d8 0x6)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x206574 0 (.base 6 (.d8 0x6)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206574 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206578 (o : Ordinary r) (h : Reached r k root 0x206578)
    {v : BitVec 8} (eq : R r k 7 + 0x6 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x20657b ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 8) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x6) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x6) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20657b
    (cmp_r8_m8_effect_step_data 0x206578 0 (by decide) (.base 7 (.d8 0x6)) (by decide) rfl rfl)
    (cmp_r8_m8_effect_exact_data 0x206578 0 (by decide) (.base 7 (.d8 0x6)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206578 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 0).setWidth 8) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op206581 (o : Ordinary r) (h : Reached r k root 0x206581) :
    Put r k root 0x206583 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206583
    (xor_r32_r32_effect_step 0x206581 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x206581 0xc0 rfl)
    h.pc code206581 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206590 (o : Ordinary r) (h : Reached r k root 0x206590) :
    Keep r k root 0x206594 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 0) (0x5) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206594
    (cmp_r64_imm8_effect_step 0x206590 0x48 0xf8 0x5 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x206590 0x48 0xf8 0x5 (by decide) rfl rfl)
    h.pc code206590 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206596 (o : Ordinary r) (h : Reached r k root 0x206596)
    {v : BitVec 8} (eq : R r k 6 + (R r k 0 <<< 0) + 0x7 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20659c 8 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 0 <<< 0) + 0x7) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 0 <<< 0) + 0x7) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20659c
    (movzx_r32_m8_rex_effect_step_data 0x206596 0x44 (by decide) 0 (.sib 6 (some 0) 0 (.d8 0x7)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x206596 0x44 (by decide) 0 (.sib 6 (some 0) 0 (.d8 0x7)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206596 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op20659c (o : Ordinary r) (h : Reached r k root 0x20659c) :
    Put r k root 0x2065a0 1 (R r k 0 + 0x1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065a0
    (lea_r64_effect_step 0x20659c 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20659c 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) rfl rfl)
    h.pc code20659c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2065a0 (o : Ordinary r) (h : Reached r k root 0x2065a0)
    {v : BitVec 8} (eq : R r k 7 + (R r k 0 <<< 0) + 0x7 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x2065a5 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 8).setWidth 8) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x7) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x7) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2065a5
    (cmp_r8_m8_rex_effect_step_data 0x2065a0 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x7)) (by decide) rfl rfl)
    (cmp_r8_m8_rex_effect_exact_data 0x2065a0 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x7)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2065a0 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 8).setWidth 8) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op2065a5 (o : Ordinary r) (h : Reached r k root 0x2065a5) :
    Put r k root 0x2065a8 0 (R r k 1) ∧
    cc (stage r (k+1)) 4 = cc (stage r k) 4 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065a8
    (mov_r64_r64_effect_step 0x2065a5 0x48 0xc8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2065a5 0x48 0xc8 (by decide) rfl)
    h.pc code2065a5 rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2065aa (o : Ordinary r) (h : Reached r k root 0x2065aa) :
    Put r k root 0x2065ad 1 (R r k 1 - 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065ad
    (dec_r64_effect_step 0x2065aa 0x48 0xc9 (by decide) rfl rfl)
    (dec_r64_effect_exact 0x2065aa 0x48 0xc9 (by decide) rfl rfl)
    h.pc code2065aa rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op2065ad (o : Ordinary r) (h : Reached r k root 0x2065ad) :
    Keep r k root 0x2065b1 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 1) (0x5) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065b1
    (cmp_r64_imm8_effect_step 0x2065ad 0x48 0xf9 0x5 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x2065ad 0x48 0xf9 0x5 (by decide) rfl rfl)
    h.pc code2065ad rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2065b7 (o : Ordinary r) (h : Reached r k root 0x2065b7)
    {v : BitVec 16} (eq : R r k 6 + 0xc = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x2065bb 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0xc) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0xc) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2065bb
    (movzx_r32_m16_effect_step_data 0x2065b7 0 (.base 6 (.d8 0xc)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x2065b7 0 (.base 6 (.d8 0xc)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2065b7 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2065bb (o : Ordinary r) (h : Reached r k root 0x2065bb) :
    Put r k root 0x2065bf 0 (mergeGPR 16 (((R r k 0).setWidth 16).rotateLeft 8) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065bf
    (rol_r16_imm8_effect_step 0x2065bb 0xc0 0x8 rfl rfl)
    (rol_r16_imm8_effect_exact 0x2065bb 0xc0 0x8 rfl rfl)
    h.pc code2065bb rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2065bf (o : Ordinary r) (h : Reached r k root 0x2065bf) :
    Put r k root 0x2065c2 0 (((R r k 0).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065c2
    (movzx_r32_r16_effect_step 0x2065bf 0xc0 rfl)
    (movzx_r32_r16_effect_exact 0x2065bf 0xc0 rfl)
    h.pc code2065bf rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2065c2 (o : Ordinary r) (h : Reached r k root 0x2065c2) :
    Keep r k root 0x2065c7 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 32) (0x800) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065c7
    (cmp_eax_imm32_effect_step 0x2065c2 0x800)
    (cmp_eax_imm32_effect_exact 0x2065c2 0x800)
    h.pc code2065c2 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2065cd (o : Ordinary r) (h : Reached r k root 0x2065cd)
    {v : BitVec 8} (eq : R r k 6 + 0xe = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x2065d1 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x45) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0xe) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0xe) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2065d1
    (cmp_m8_imm8_effect_step_data 0x2065cd (.base 6 (.d8 0xe)) (by decide) rfl rfl 0x45)
    (cmp_m8_imm8_effect_exact_data 0x2065cd (.base 6 (.d8 0xe)) (by decide) rfl rfl 0x45)
    ⟨h.pc,rd.limit,rd⟩ code2065cd rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x45)
  rw [← read]
  exact exactFlags e.flags

theorem op2065d7 (o : Ordinary r) (h : Reached r k root 0x2065d7)
    {v : BitVec 16} (eq : R r k 6 + 0x10 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x2065db 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x10) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x10) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2065db
    (movzx_r32_m16_effect_step_data 0x2065d7 1 (.base 6 (.d8 0x10)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x2065d7 1 (.base 6 (.d8 0x10)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2065d7 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2065db (o : Ordinary r) (h : Reached r k root 0x2065db) :
    Put r k root 0x2065df 1 (mergeGPR 16 (((R r k 1).setWidth 16).rotateLeft 8) (R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065df
    (rol_r16_imm8_effect_step 0x2065db 0xc1 0x8 rfl rfl)
    (rol_r16_imm8_effect_exact 0x2065db 0xc1 0x8 rfl rfl)
    h.pc code2065db rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op2065df (o : Ordinary r) (h : Reached r k root 0x2065df) :
    Put r k root 0x2065e1 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065e1
    (xor_r32_r32_effect_step 0x2065df 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2065df 0xc0 rfl)
    h.pc code2065df rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2065e1 (o : Ordinary r) (h : Reached r k root 0x2065e1) :
    Keep r k root 0x2065e5 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 1).setWidth 16) (0x28) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065e5
    (cmp_r16_imm8_effect_step 0x2065e1 0xf9 0x28 rfl rfl)
    (cmp_r16_imm8_effect_exact 0x2065e1 0xf9 0x28 rfl rfl)
    h.pc code2065e1 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2065eb (o : Ordinary r) (h : Reached r k root 0x2065eb) :
    Put r k root 0x2065ee 1 (((R r k 1).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065ee
    (movzx_r32_r16_effect_step 0x2065eb 0xc9 rfl)
    (movzx_r32_r16_effect_exact 0x2065eb 0xc9 rfl)
    h.pc code2065eb rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2065ee (o : Ordinary r) (h : Reached r k root 0x2065ee) :
    Put r k root 0x2065f2 8 (((R r k 1 + 0xe).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065f2
    (lea_r32_rex_effect_step 0x2065ee 0x44 (by decide) 0 (.base 1 (.d8 0xe)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x2065ee 0x44 (by decide) 0 (.base 1 (.d8 0xe)) (by decide) rfl rfl)
    h.pc code2065ee rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op2065f2 (o : Ordinary r) (h : Reached r k root 0x2065f2) :
    Keep r k root 0x2065f5 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 8) (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2065f5
    (cmp_r64_r64_effect_step 0x2065f2 0x49 0xd0 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x2065f2 0x49 0xd0 (by decide) rfl)
    h.pc code2065f2 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2065fb (o : Ordinary r) (h : Reached r k root 0x2065fb)
    {v : BitVec 8} (eq : R r k 6 + 0x14 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2065ff 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x14) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x14) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2065ff
    (movzx_r32_m8_effect_step_data 0x2065fb 0 (.base 6 (.d8 0x14)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2065fb 0 (.base 6 (.d8 0x14)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2065fb rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2065ff (o : Ordinary r) (h : Reached r k root 0x2065ff)
    {v : BitVec 8} (eq : R r k 6 + 0x15 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206603 2 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x15) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x15) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206603
    (movzx_r32_m8_effect_step_data 0x2065ff 2 (.base 6 (.d8 0x15)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2065ff 2 (.base 6 (.d8 0x15)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2065ff rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op206603 (o : Ordinary r) (h : Reached r k root 0x206603) :
    Put r k root 0x206606 0 (((R r k 0).setWidth 32 &&& 0x3f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206606
    (and_r32_imm8_effect_step 0x206603 0xe0 0x3f rfl rfl)
    (and_r32_imm8_effect_exact 0x206603 0xe0 0x3f rfl rfl)
    h.pc code206603 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206606 (o : Ordinary r) (h : Reached r k root 0x206606) :
    Put r k root 0x206609 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206609
    (shl_r32_imm8_effect_step 0x206606 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x206606 0xe0 0x8 rfl rfl)
    h.pc code206606 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206609 (o : Ordinary r) (h : Reached r k root 0x206609) :
    Put r k root 0x20660c 0 (mergeGPR 16 ((R r k 0).setWidth 16 ||| (R r k 2).setWidth 16) (R r k 0)) ∧
    cc (stage r (k+1)) 4 = decide ((R r k 0).setWidth 16 ||| (R r k 2).setWidth 16 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20660c
    (or_r16_r16_effect_step 0x206609 0xd0 rfl)
    (or_r16_r16_effect_exact 0x206609 0xd0 rfl)
    h.pc code206609 rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 0).setWidth 16 ||| (R r k 2).setWidth 16) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op206612 (o : Ordinary r) (h : Reached r k root 0x206612)
    {v : BitVec 8} (eq : R r k 6 + 0x17 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x206616 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x17) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x17) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206616
    (cmp_m8_imm8_effect_step_data 0x206612 (.base 6 (.d8 0x17)) (by decide) rfl rfl 0x6)
    (cmp_m8_imm8_effect_exact_data 0x206612 (.base 6 (.d8 0x17)) (by decide) rfl rfl 0x6)
    ⟨h.pc,rd.limit,rd⟩ code206612 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x6)
  rw [← read]
  exact exactFlags e.flags

theorem op20661c (o : Ordinary r) (h : Reached r k root 0x20661c)
    {v : BitVec 8} (eq : R r k 6 + 0x1a = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206620 2 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1a) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1a) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206620
    (movzx_r32_m8_effect_step_data 0x20661c 2 (.base 6 (.d8 0x1a)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20661c 2 (.base 6 (.d8 0x1a)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20661c rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op206620 (o : Ordinary r) (h : Reached r k root 0x206620) :
    Put r k root 0x206622 0 (((R r k 2).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206622
    (mov_r32_r32_effect_step 0x206620 0xd0 rfl)
    (mov_r32_r32_effect_exact 0x206620 0xd0 rfl)
    h.pc code206620 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206622 (o : Ordinary r) (h : Reached r k root 0x206622) :
    Put r k root 0x206625 0 (((R r k 0).setWidth 32 <<< 0x18).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206625
    (shl_r32_imm8_effect_step 0x206622 0xe0 0x18 rfl rfl)
    (shl_r32_imm8_effect_exact 0x206622 0xe0 0x18 rfl rfl)
    h.pc code206622 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206625 (o : Ordinary r) (h : Reached r k root 0x206625)
    {v : BitVec 8} (eq : R r k 6 + 0x1b = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20662a 9 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1b) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1b) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20662a
    (movzx_r32_m8_rex_effect_step_data 0x206625 0x44 (by decide) 1 (.base 6 (.d8 0x1b)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x206625 0x44 (by decide) 1 (.base 6 (.d8 0x1b)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206625 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op20662a (o : Ordinary r) (h : Reached r k root 0x20662a) :
    Put r k root 0x20662d 8 (((R r k 9).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20662d
    (mov_r32_r32_rex_effect_step 0x20662a 0x45 0xc8 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x20662a 0x45 0xc8 (by decide) rfl)
    h.pc code20662a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op20662d (o : Ordinary r) (h : Reached r k root 0x20662d) :
    Put r k root 0x206631 8 (((R r k 8).setWidth 32 <<< 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206631
    (shl_r32_imm8_rex_effect_step 0x20662d 0x41 0xe0 0x10 (by decide) rfl rfl)
    (shl_r32_imm8_rex_effect_exact 0x20662d 0x41 0xe0 0x10 (by decide) rfl rfl)
    h.pc code20662d rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op206631 (o : Ordinary r) (h : Reached r k root 0x206631) :
    Put r k root 0x206634 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206634
    (or_r32_r32_rex_effect_step 0x206631 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x206631 0x41 0xc0 (by decide) rfl)
    h.pc code206631 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op206634 (o : Ordinary r) (h : Reached r k root 0x206634)
    {v : BitVec 8} (eq : R r k 6 + 0x1c = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206638 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1c) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1c) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206638
    (movzx_r32_m8_effect_step_data 0x206634 0 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x206634 0 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206634 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206638 (o : Ordinary r) (h : Reached r k root 0x206638) :
    Put r k root 0x20663b 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20663b
    (shl_r32_imm8_effect_step 0x206638 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x206638 0xe0 0x8 rfl rfl)
    h.pc code206638 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20663b (o : Ordinary r) (h : Reached r k root 0x20663b) :
    Put r k root 0x20663e 0 (((R r k 0).setWidth 32 ||| (R r k 8).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20663e
    (or_r32_r32_rex_effect_step 0x20663b 0x44 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x20663b 0x44 0xc0 (by decide) rfl)
    h.pc code20663b rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20663e (o : Ordinary r) (h : Reached r k root 0x20663e)
    {v : BitVec 8} (eq : R r k 6 + 0x1d = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206643 8 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1d) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1d) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206643
    (movzx_r32_m8_rex_effect_step_data 0x20663e 0x44 (by decide) 0 (.base 6 (.d8 0x1d)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x20663e 0x44 (by decide) 0 (.base 6 (.d8 0x1d)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20663e rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op206643 (o : Ordinary r) (h : Reached r k root 0x206643) :
    Put r k root 0x206646 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206646
    (or_r32_r32_rex_effect_step 0x206643 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x206643 0x41 0xc0 (by decide) rfl)
    h.pc code206643 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op206646 (o : Ordinary r) (h : Reached r k root 0x206646)
    {v : BitVec 32} (eq : R r k 7 + 0xc = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x20664a ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 8).setWidth 32) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0xc) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0xc) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20664a
    (cmp_r32_m32_rex_effect_step_data 0x206646 0x44 (by decide) 0 (.base 7 (.d8 0xc)) (by decide) rfl rfl)
    (cmp_r32_m32_rex_effect_exact_data 0x206646 0x44 (by decide) 0 (.base 7 (.d8 0xc)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206646 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 8).setWidth 32) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op206650 (o : Ordinary r) (h : Reached r k root 0x206650)
    {v : BitVec 8} (eq : R r k 6 + 0x1e = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206655 8 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1e) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1e) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206655
    (movzx_r32_m8_rex_effect_step_data 0x206650 0x44 (by decide) 0 (.base 6 (.d8 0x1e)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x206650 0x44 (by decide) 0 (.base 6 (.d8 0x1e)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206650 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op206655 (o : Ordinary r) (h : Reached r k root 0x206655) :
    Put r k root 0x206658 0 (((R r k 8).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206658
    (mov_r32_r32_rex_effect_step 0x206655 0x44 0xc0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x206655 0x44 0xc0 (by decide) rfl)
    h.pc code206655 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206658 (o : Ordinary r) (h : Reached r k root 0x206658) :
    Put r k root 0x20665b 0 (((R r k 0).setWidth 32 <<< 0x18).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20665b
    (shl_r32_imm8_effect_step 0x206658 0xe0 0x18 rfl rfl)
    (shl_r32_imm8_effect_exact 0x206658 0xe0 0x18 rfl rfl)
    h.pc code206658 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20665b (o : Ordinary r) (h : Reached r k root 0x20665b)
    {v : BitVec 8} (eq : R r k 6 + 0x1f = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206660 10 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1f) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1f) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206660
    (movzx_r32_m8_rex_effect_step_data 0x20665b 0x44 (by decide) 2 (.base 6 (.d8 0x1f)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x20665b 0x44 (by decide) 2 (.base 6 (.d8 0x1f)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20665b rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem op206660 (o : Ordinary r) (h : Reached r k root 0x206660) :
    Put r k root 0x206663 11 (((R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206663
    (mov_r32_r32_rex_effect_step 0x206660 0x45 0xd3 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x206660 0x45 0xd3 (by decide) rfl)
    h.pc code206660 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op206663 (o : Ordinary r) (h : Reached r k root 0x206663) :
    Put r k root 0x206667 11 (((R r k 11).setWidth 32 <<< 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206667
    (shl_r32_imm8_rex_effect_step 0x206663 0x41 0xe3 0x10 (by decide) rfl rfl)
    (shl_r32_imm8_rex_effect_exact 0x206663 0x41 0xe3 0x10 (by decide) rfl rfl)
    h.pc code206663 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op206667 (o : Ordinary r) (h : Reached r k root 0x206667) :
    Put r k root 0x20666a 11 (((R r k 11).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20666a
    (or_r32_r32_rex_effect_step 0x206667 0x41 0xc3 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x206667 0x41 0xc3 (by decide) rfl)
    h.pc code206667 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op20666a (o : Ordinary r) (h : Reached r k root 0x20666a)
    {v : BitVec 8} (eq : R r k 6 + 0x20 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20666e 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x20) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x20) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20666e
    (movzx_r32_m8_effect_step_data 0x20666a 0 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20666a 0 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20666a rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20666e (o : Ordinary r) (h : Reached r k root 0x20666e) :
    Put r k root 0x206671 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206671
    (shl_r32_imm8_effect_step 0x20666e 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20666e 0xe0 0x8 rfl rfl)
    h.pc code20666e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206671 (o : Ordinary r) (h : Reached r k root 0x206671) :
    Put r k root 0x206674 0 (((R r k 0).setWidth 32 ||| (R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206674
    (or_r32_r32_rex_effect_step 0x206671 0x44 0xd8 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x206671 0x44 0xd8 (by decide) rfl)
    h.pc code206671 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206674 (o : Ordinary r) (h : Reached r k root 0x206674)
    {v : BitVec 8} (eq : R r k 6 + 0x21 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206679 11 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x21) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x21) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206679
    (movzx_r32_m8_rex_effect_step_data 0x206674 0x44 (by decide) 3 (.base 6 (.d8 0x21)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x206674 0x44 (by decide) 3 (.base 6 (.d8 0x21)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206674 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op206679 (o : Ordinary r) (h : Reached r k root 0x206679) :
    Put r k root 0x20667c 11 (((R r k 11).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20667c
    (or_r32_r32_rex_effect_step 0x206679 0x41 0xc3 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x206679 0x41 0xc3 (by decide) rfl)
    h.pc code206679 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op20667c (o : Ordinary r) (h : Reached r k root 0x20667c) :
    Put r k root 0x20667e 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20667e
    (xor_r32_r32_effect_step 0x20667c 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x20667c 0xc0 rfl)
    h.pc code20667c rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20667e (o : Ordinary r) (h : Reached r k root 0x20667e)
    {v : BitVec 32} (eq : R r k 7 + 0x10 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x206682 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 11).setWidth 32) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x10) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x10) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206682
    (cmp_r32_m32_rex_effect_step_data 0x20667e 0x44 (by decide) 3 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
    (cmp_r32_m32_rex_effect_exact_data 0x20667e 0x44 (by decide) 3 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20667e rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 11).setWidth 32) (v)
  rw [← read]
  exact exactFlags e.flags

end Net
end JobChannel.HTTPS.Agent.Low
