import Harness.Proofs.NetTrace
import Harness.Proofs.NetBytes
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.AccImm32.Triple
import X86Proofs.Instructions.Xor.Generated.Imm8.Triple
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

theorem op207560 (o : Ordinary r) (h : Reached r k root 0x207560) :
    Put r k root 0x207564 0 (R r k 2 + 0xffffffffffffffca) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207564
    (lea_r64_effect_step 0x207560 0x48 (by decide) 0 (.base 2 (.d8 0xca)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207560 0x48 (by decide) 0 (.base 2 (.d8 0xca)) (by decide) rfl rfl)
    h.pc code207560 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207564 (o : Ordinary r) (h : Reached r k root 0x207564) :
    Keep r k root 0x20756a ∧
    flags (stage r (k+1)) = cmpSpec (R r k 0) (0x5b4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20756a
    (cmp_rax_imm32_effect_step 0x207564 0x48 0x5b4 (by decide))
    (cmp_rax_imm32_effect_exact 0x207564 0x48 0x5b4 (by decide))
    h.pc code207564 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op207570 (o : Ordinary r) (h : Reached r k root 0x207570) :
    Put r k root 0x207573 8 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207573
    (xor_r32_r32_rex_effect_step 0x207570 0x45 0xc0 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x207570 0x45 0xc0 (by decide) rfl)
    h.pc code207570 rfl rfl
  · refine put step o (by have z : reg t 8 = ((R r k 8).setWidth 32 ^^^ (R r k 8).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207573 (o : Ordinary r) (h : Reached r k root 0x207573)
    {v : BitVec 32} (eq : R r k 6 + 0x0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x207575 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207575
    (mov_r32_m32_low_effect_step_data 0x207573 0 (.base 6 .none) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x207573 0 (.base 6 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207573 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207575 (o : Ordinary r) (h : Reached r k root 0x207575)
    {v : BitVec 32} (eq : R r k 7 + 0x6 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x207578 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x6) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x6) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207578
    (mov_r32_m32_low_effect_step_data 0x207575 1 (.base 7 (.d8 0x6)) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x207575 1 (.base 7 (.d8 0x6)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207575 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207578 (o : Ordinary r) (h : Reached r k root 0x207578) :
    Put r k root 0x20757a 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20757a
    (xor_r32_r32_effect_step 0x207578 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x207578 0xc8 rfl)
    h.pc code207578 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20757a (o : Ordinary r) (h : Reached r k root 0x20757a) :
    Put r k root 0x20757d 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20757d
    (or_r32_r32_rex_effect_step 0x20757a 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x20757a 0x41 0xc0 (by decide) rfl)
    h.pc code20757a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op20757d (o : Ordinary r) (h : Reached r k root 0x20757d)
    {v : BitVec 16} (eq : R r k 6 + 0x4 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x207581 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x4) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x4) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207581
    (movzx_r32_m16_effect_step_data 0x20757d 0 (.base 6 (.d8 0x4)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x20757d 0 (.base 6 (.d8 0x4)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20757d rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207581 (o : Ordinary r) (h : Reached r k root 0x207581)
    {v : BitVec 16} (eq : R r k 7 + 0xa = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x207585 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0xa) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0xa) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207585
    (movzx_r32_m16_effect_step_data 0x207581 1 (.base 7 (.d8 0xa)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x207581 1 (.base 7 (.d8 0xa)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207581 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207585 (o : Ordinary r) (h : Reached r k root 0x207585) :
    Put r k root 0x207587 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207587
    (xor_r32_r32_effect_step 0x207585 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x207585 0xc8 rfl)
    h.pc code207585 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207587 (o : Ordinary r) (h : Reached r k root 0x207587) :
    Put r k root 0x20758a 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20758a
    (or_r32_r32_rex_effect_step 0x207587 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207587 0x41 0xc0 (by decide) rfl)
    h.pc code207587 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op20758a (o : Ordinary r) (h : Reached r k root 0x20758a)
    {v : BitVec 32} (eq : R r k 6 + 0x6 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x20758d 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x6) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x6) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20758d
    (mov_r32_m32_low_effect_step_data 0x20758a 0 (.base 6 (.d8 0x6)) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x20758a 0 (.base 6 (.d8 0x6)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20758a rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20758d (o : Ordinary r) (h : Reached r k root 0x20758d)
    {v : BitVec 32} (eq : R r k 7 + 0x0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x20758f 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20758f
    (mov_r32_m32_low_effect_step_data 0x20758d 1 (.base 7 .none) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x20758d 1 (.base 7 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20758d rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20758f (o : Ordinary r) (h : Reached r k root 0x20758f) :
    Put r k root 0x207591 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207591
    (xor_r32_r32_effect_step 0x20758f 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x20758f 0xc8 rfl)
    h.pc code20758f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207591 (o : Ordinary r) (h : Reached r k root 0x207591) :
    Put r k root 0x207594 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207594
    (or_r32_r32_rex_effect_step 0x207591 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207591 0x41 0xc0 (by decide) rfl)
    h.pc code207591 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207594 (o : Ordinary r) (h : Reached r k root 0x207594)
    {v : BitVec 16} (eq : R r k 6 + 0xa = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x207598 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0xa) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0xa) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207598
    (movzx_r32_m16_effect_step_data 0x207594 0 (.base 6 (.d8 0xa)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x207594 0 (.base 6 (.d8 0xa)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207594 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207598 (o : Ordinary r) (h : Reached r k root 0x207598)
    {v : BitVec 16} (eq : R r k 7 + 0x4 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x20759c 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x4) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x4) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20759c
    (movzx_r32_m16_effect_step_data 0x207598 1 (.base 7 (.d8 0x4)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x207598 1 (.base 7 (.d8 0x4)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207598 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20759c (o : Ordinary r) (h : Reached r k root 0x20759c) :
    Put r k root 0x20759e 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20759e
    (xor_r32_r32_effect_step 0x20759c 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x20759c 0xc8 rfl)
    h.pc code20759c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20759e (o : Ordinary r) (h : Reached r k root 0x20759e) :
    Put r k root 0x2075a1 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075a1
    (or_r32_r32_rex_effect_step 0x20759e 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x20759e 0x41 0xc0 (by decide) rfl)
    h.pc code20759e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2075a1 (o : Ordinary r) (h : Reached r k root 0x2075a1)
    {v : BitVec 8} (eq : R r k 6 + 0xc = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075a5 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0xc) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0xc) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075a5
    (movzx_r32_m8_effect_step_data 0x2075a1 0 (.base 6 (.d8 0xc)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075a1 0 (.base 6 (.d8 0xc)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075a1 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2075a5 (o : Ordinary r) (h : Reached r k root 0x2075a5) :
    Put r k root 0x2075a8 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075a8
    (shl_r32_imm8_effect_step 0x2075a5 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2075a5 0xe0 0x8 rfl rfl)
    h.pc code2075a5 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075a8 (o : Ordinary r) (h : Reached r k root 0x2075a8)
    {v : BitVec 8} (eq : R r k 6 + 0xd = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075ac 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0xd) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0xd) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075ac
    (movzx_r32_m8_effect_step_data 0x2075a8 1 (.base 6 (.d8 0xd)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075a8 1 (.base 6 (.d8 0xd)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075a8 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2075ac (o : Ordinary r) (h : Reached r k root 0x2075ac) :
    Put r k root 0x2075ae 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075ae
    (or_r32_r32_effect_step 0x2075ac 0xc8 rfl)
    (or_r32_r32_effect_exact 0x2075ac 0xc8 rfl)
    h.pc code2075ac rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075ae (o : Ordinary r) (h : Reached r k root 0x2075ae) :
    Put r k root 0x2075b3 0 (((R r k 0).setWidth 32 ^^^ 0x800).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075b3
    (xor_eax_imm32_effect_step 0x2075ae 0x800)
    (xor_eax_imm32_effect_exact 0x2075ae 0x800)
    h.pc code2075ae rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075b3 (o : Ordinary r) (h : Reached r k root 0x2075b3) :
    Put r k root 0x2075b6 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075b6
    (or_r32_r32_rex_effect_step 0x2075b3 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2075b3 0x41 0xc0 (by decide) rfl)
    h.pc code2075b3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2075b6 (o : Ordinary r) (h : Reached r k root 0x2075b6)
    {v : BitVec 8} (eq : R r k 6 + 0xe = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075ba 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0xe) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0xe) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075ba
    (movzx_r32_m8_effect_step_data 0x2075b6 0 (.base 6 (.d8 0xe)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075b6 0 (.base 6 (.d8 0xe)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075b6 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2075ba (o : Ordinary r) (h : Reached r k root 0x2075ba) :
    Put r k root 0x2075bd 0 (((R r k 0).setWidth 32 ^^^ 0x45).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075bd
    (xor_r32_imm8_effect_step 0x2075ba 0xf0 0x45 rfl rfl)
    (xor_r32_imm8_effect_exact 0x2075ba 0xf0 0x45 rfl rfl)
    h.pc code2075ba rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075bd (o : Ordinary r) (h : Reached r k root 0x2075bd) :
    Put r k root 0x2075c0 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075c0
    (or_r32_r32_rex_effect_step 0x2075bd 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2075bd 0x41 0xc0 (by decide) rfl)
    h.pc code2075bd rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2075c0 (o : Ordinary r) (h : Reached r k root 0x2075c0)
    {v : BitVec 8} (eq : R r k 6 + 0x14 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075c4 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x14) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x14) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075c4
    (movzx_r32_m8_effect_step_data 0x2075c0 0 (.base 6 (.d8 0x14)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075c0 0 (.base 6 (.d8 0x14)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075c0 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2075c4 (o : Ordinary r) (h : Reached r k root 0x2075c4) :
    Put r k root 0x2075c7 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075c7
    (shl_r32_imm8_effect_step 0x2075c4 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2075c4 0xe0 0x8 rfl rfl)
    h.pc code2075c4 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075c7 (o : Ordinary r) (h : Reached r k root 0x2075c7)
    {v : BitVec 8} (eq : R r k 6 + 0x15 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075cb 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x15) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x15) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075cb
    (movzx_r32_m8_effect_step_data 0x2075c7 1 (.base 6 (.d8 0x15)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075c7 1 (.base 6 (.d8 0x15)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075c7 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2075cb (o : Ordinary r) (h : Reached r k root 0x2075cb) :
    Put r k root 0x2075cd 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075cd
    (or_r32_r32_effect_step 0x2075cb 0xc8 rfl)
    (or_r32_r32_effect_exact 0x2075cb 0xc8 rfl)
    h.pc code2075cb rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075cd (o : Ordinary r) (h : Reached r k root 0x2075cd) :
    Put r k root 0x2075d2 0 (((R r k 0).setWidth 32 &&& 0x3fff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075d2
    (and_eax_imm32_effect_step 0x2075cd 0x3fff)
    (and_eax_imm32_effect_exact 0x2075cd 0x3fff)
    h.pc code2075cd rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075d2 (o : Ordinary r) (h : Reached r k root 0x2075d2) :
    Put r k root 0x2075d5 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075d5
    (or_r32_r32_rex_effect_step 0x2075d2 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2075d2 0x41 0xc0 (by decide) rfl)
    h.pc code2075d2 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2075d5 (o : Ordinary r) (h : Reached r k root 0x2075d5)
    {v : BitVec 8} (eq : R r k 6 + 0x17 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075d9 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x17) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x17) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075d9
    (movzx_r32_m8_effect_step_data 0x2075d5 0 (.base 6 (.d8 0x17)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075d5 0 (.base 6 (.d8 0x17)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075d5 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2075d9 (o : Ordinary r) (h : Reached r k root 0x2075d9) :
    Put r k root 0x2075dc 0 (((R r k 0).setWidth 32 ^^^ 0x6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075dc
    (xor_r32_imm8_effect_step 0x2075d9 0xf0 0x6 rfl rfl)
    (xor_r32_imm8_effect_exact 0x2075d9 0xf0 0x6 rfl rfl)
    h.pc code2075d9 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075dc (o : Ordinary r) (h : Reached r k root 0x2075dc) :
    Put r k root 0x2075df 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075df
    (or_r32_r32_rex_effect_step 0x2075dc 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2075dc 0x41 0xc0 (by decide) rfl)
    h.pc code2075dc rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op2075df (o : Ordinary r) (h : Reached r k root 0x2075df)
    {v : BitVec 8} (eq : R r k 6 + 0x1a = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075e3 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1a) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1a) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075e3
    (movzx_r32_m8_effect_step_data 0x2075df 0 (.base 6 (.d8 0x1a)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075df 0 (.base 6 (.d8 0x1a)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075df rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2075e3 (o : Ordinary r) (h : Reached r k root 0x2075e3) :
    Put r k root 0x2075e6 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075e6
    (shl_r32_imm8_effect_step 0x2075e3 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2075e3 0xe0 0x8 rfl rfl)
    h.pc code2075e3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075e6 (o : Ordinary r) (h : Reached r k root 0x2075e6)
    {v : BitVec 8} (eq : R r k 6 + 0x1b = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075ea 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1b) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1b) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075ea
    (movzx_r32_m8_effect_step_data 0x2075e6 1 (.base 6 (.d8 0x1b)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075e6 1 (.base 6 (.d8 0x1b)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075e6 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2075ea (o : Ordinary r) (h : Reached r k root 0x2075ea) :
    Put r k root 0x2075ec 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075ec
    (or_r32_r32_effect_step 0x2075ea 0xc8 rfl)
    (or_r32_r32_effect_exact 0x2075ea 0xc8 rfl)
    h.pc code2075ea rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075ec (o : Ordinary r) (h : Reached r k root 0x2075ec) :
    Put r k root 0x2075ef 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075ef
    (shl_r32_imm8_effect_step 0x2075ec 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2075ec 0xe0 0x8 rfl rfl)
    h.pc code2075ec rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075ef (o : Ordinary r) (h : Reached r k root 0x2075ef)
    {v : BitVec 8} (eq : R r k 6 + 0x1c = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075f3 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1c) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1c) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075f3
    (movzx_r32_m8_effect_step_data 0x2075ef 1 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075ef 1 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075ef rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2075f3 (o : Ordinary r) (h : Reached r k root 0x2075f3) :
    Put r k root 0x2075f5 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075f5
    (or_r32_r32_effect_step 0x2075f3 0xc8 rfl)
    (or_r32_r32_effect_exact 0x2075f3 0xc8 rfl)
    h.pc code2075f3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075f5 (o : Ordinary r) (h : Reached r k root 0x2075f5) :
    Put r k root 0x2075f8 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075f8
    (shl_r32_imm8_effect_step 0x2075f5 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2075f5 0xe0 0x8 rfl rfl)
    h.pc code2075f5 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075f8 (o : Ordinary r) (h : Reached r k root 0x2075f8)
    {v : BitVec 8} (eq : R r k 6 + 0x1d = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2075fc 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1d) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1d) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2075fc
    (movzx_r32_m8_effect_step_data 0x2075f8 1 (.base 6 (.d8 0x1d)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2075f8 1 (.base 6 (.d8 0x1d)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075f8 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2075fc (o : Ordinary r) (h : Reached r k root 0x2075fc) :
    Put r k root 0x2075fe 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2075fe
    (or_r32_r32_effect_step 0x2075fc 0xc8 rfl)
    (or_r32_r32_effect_exact 0x2075fc 0xc8 rfl)
    h.pc code2075fc rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2075fe (o : Ordinary r) (h : Reached r k root 0x2075fe)
    {v : BitVec 32} (eq : R r k 7 + 0x10 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x207601 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x10) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x10) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207601
    (mov_r32_m32_low_effect_step_data 0x2075fe 1 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x2075fe 1 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2075fe rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207601 (o : Ordinary r) (h : Reached r k root 0x207601) :
    Put r k root 0x207603 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207603
    (xor_r32_r32_effect_step 0x207601 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x207601 0xc8 rfl)
    h.pc code207601 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207603 (o : Ordinary r) (h : Reached r k root 0x207603) :
    Put r k root 0x207606 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207606
    (or_r32_r32_rex_effect_step 0x207603 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207603 0x41 0xc0 (by decide) rfl)
    h.pc code207603 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207606 (o : Ordinary r) (h : Reached r k root 0x207606)
    {v : BitVec 8} (eq : R r k 6 + 0x1e = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20760a 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1e) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1e) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20760a
    (movzx_r32_m8_effect_step_data 0x207606 0 (.base 6 (.d8 0x1e)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207606 0 (.base 6 (.d8 0x1e)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207606 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20760a (o : Ordinary r) (h : Reached r k root 0x20760a) :
    Put r k root 0x20760d 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20760d
    (shl_r32_imm8_effect_step 0x20760a 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20760a 0xe0 0x8 rfl rfl)
    h.pc code20760a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20760d (o : Ordinary r) (h : Reached r k root 0x20760d)
    {v : BitVec 8} (eq : R r k 6 + 0x1f = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207611 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1f) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1f) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207611
    (movzx_r32_m8_effect_step_data 0x20760d 1 (.base 6 (.d8 0x1f)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20760d 1 (.base 6 (.d8 0x1f)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20760d rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207611 (o : Ordinary r) (h : Reached r k root 0x207611) :
    Put r k root 0x207613 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207613
    (or_r32_r32_effect_step 0x207611 0xc8 rfl)
    (or_r32_r32_effect_exact 0x207611 0xc8 rfl)
    h.pc code207611 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207613 (o : Ordinary r) (h : Reached r k root 0x207613) :
    Put r k root 0x207616 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207616
    (shl_r32_imm8_effect_step 0x207613 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x207613 0xe0 0x8 rfl rfl)
    h.pc code207613 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207616 (o : Ordinary r) (h : Reached r k root 0x207616)
    {v : BitVec 8} (eq : R r k 6 + 0x20 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20761a 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x20) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x20) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20761a
    (movzx_r32_m8_effect_step_data 0x207616 1 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207616 1 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207616 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20761a (o : Ordinary r) (h : Reached r k root 0x20761a) :
    Put r k root 0x20761c 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20761c
    (or_r32_r32_effect_step 0x20761a 0xc8 rfl)
    (or_r32_r32_effect_exact 0x20761a 0xc8 rfl)
    h.pc code20761a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20761c (o : Ordinary r) (h : Reached r k root 0x20761c) :
    Put r k root 0x20761f 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20761f
    (shl_r32_imm8_effect_step 0x20761c 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20761c 0xe0 0x8 rfl rfl)
    h.pc code20761c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20761f (o : Ordinary r) (h : Reached r k root 0x20761f)
    {v : BitVec 8} (eq : R r k 6 + 0x21 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207623 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x21) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x21) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207623
    (movzx_r32_m8_effect_step_data 0x20761f 1 (.base 6 (.d8 0x21)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20761f 1 (.base 6 (.d8 0x21)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20761f rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207623 (o : Ordinary r) (h : Reached r k root 0x207623) :
    Put r k root 0x207625 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207625
    (or_r32_r32_effect_step 0x207623 0xc8 rfl)
    (or_r32_r32_effect_exact 0x207623 0xc8 rfl)
    h.pc code207623 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207625 (o : Ordinary r) (h : Reached r k root 0x207625)
    {v : BitVec 32} (eq : R r k 7 + 0xc = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x207628 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0xc) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0xc) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207628
    (mov_r32_m32_low_effect_step_data 0x207625 1 (.base 7 (.d8 0xc)) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x207625 1 (.base 7 (.d8 0xc)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207625 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207628 (o : Ordinary r) (h : Reached r k root 0x207628) :
    Put r k root 0x20762a 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20762a
    (xor_r32_r32_effect_step 0x207628 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x207628 0xc8 rfl)
    h.pc code207628 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20762a (o : Ordinary r) (h : Reached r k root 0x20762a) :
    Put r k root 0x20762d 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20762d
    (or_r32_r32_rex_effect_step 0x20762a 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x20762a 0x41 0xc0 (by decide) rfl)
    h.pc code20762a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op20762d (o : Ordinary r) (h : Reached r k root 0x20762d)
    {v : BitVec 8} (eq : R r k 6 + 0x22 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207631 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x22) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x22) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207631
    (movzx_r32_m8_effect_step_data 0x20762d 0 (.base 6 (.d8 0x22)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20762d 0 (.base 6 (.d8 0x22)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20762d rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207631 (o : Ordinary r) (h : Reached r k root 0x207631) :
    Put r k root 0x207634 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207634
    (shl_r32_imm8_effect_step 0x207631 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x207631 0xe0 0x8 rfl rfl)
    h.pc code207631 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207634 (o : Ordinary r) (h : Reached r k root 0x207634)
    {v : BitVec 8} (eq : R r k 6 + 0x23 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207638 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x23) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x23) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207638
    (movzx_r32_m8_effect_step_data 0x207634 1 (.base 6 (.d8 0x23)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207634 1 (.base 6 (.d8 0x23)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207634 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207638 (o : Ordinary r) (h : Reached r k root 0x207638) :
    Put r k root 0x20763a 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20763a
    (or_r32_r32_effect_step 0x207638 0xc8 rfl)
    (or_r32_r32_effect_exact 0x207638 0xc8 rfl)
    h.pc code207638 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20763a (o : Ordinary r) (h : Reached r k root 0x20763a)
    {v : BitVec 16} (eq : R r k 7 + 0x14 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x20763e 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x14) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x14) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20763e
    (movzx_r32_m16_effect_step_data 0x20763a 1 (.base 7 (.d8 0x14)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x20763a 1 (.base 7 (.d8 0x14)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20763a rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20763e (o : Ordinary r) (h : Reached r k root 0x20763e) :
    Put r k root 0x207640 0 (((R r k 0).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207640
    (xor_r32_r32_effect_step 0x20763e 0xc8 rfl)
    (xor_r32_r32_effect_exact 0x20763e 0xc8 rfl)
    h.pc code20763e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207640 (o : Ordinary r) (h : Reached r k root 0x207640) :
    Put r k root 0x207643 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207643
    (or_r32_r32_rex_effect_step 0x207640 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207640 0x41 0xc0 (by decide) rfl)
    h.pc code207640 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207643 (o : Ordinary r) (h : Reached r k root 0x207643)
    {v : BitVec 8} (eq : R r k 6 + 0x10 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x207647 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x10) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x10) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207647
    (movzx_r32_m8_effect_step_data 0x207643 0 (.base 6 (.d8 0x10)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x207643 0 (.base 6 (.d8 0x10)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207643 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207647 (o : Ordinary r) (h : Reached r k root 0x207647) :
    Put r k root 0x20764a 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20764a
    (shl_r32_imm8_effect_step 0x207647 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x207647 0xe0 0x8 rfl rfl)
    h.pc code207647 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20764a (o : Ordinary r) (h : Reached r k root 0x20764a)
    {v : BitVec 8} (eq : R r k 6 + 0x11 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20764e 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x11) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x11) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20764e
    (movzx_r32_m8_effect_step_data 0x20764a 1 (.base 6 (.d8 0x11)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20764a 1 (.base 6 (.d8 0x11)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20764a rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20764e (o : Ordinary r) (h : Reached r k root 0x20764e) :
    Put r k root 0x207650 0 (((R r k 0).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207650
    (or_r32_r32_effect_step 0x20764e 0xc8 rfl)
    (or_r32_r32_effect_exact 0x20764e 0xc8 rfl)
    h.pc code20764e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207650 (o : Ordinary r) (h : Reached r k root 0x207650) :
    Put r k root 0x207653 9 (((R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207653
    (mov_r32_r32_rex_effect_step 0x207650 0x41 0xc1 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x207650 0x41 0xc1 (by decide) rfl)
    h.pc code207650 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207653 (o : Ordinary r) (h : Reached r k root 0x207653) :
    Put r k root 0x207657 0 (((R r k 9 + 0xffffffffffffffd8).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207657
    (lea_r32_rex_effect_step 0x207653 0x41 (by decide) 0 (.base 9 (.d8 0xd8)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x207653 0x41 (by decide) 0 (.base 9 (.d8 0xd8)) (by decide) rfl rfl)
    h.pc code207653 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207657 (o : Ordinary r) (h : Reached r k root 0x207657) :
    Put r k root 0x20765a 0 (((R r k 0).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20765a
    (shr_r32_imm8_effect_step 0x207657 0xe8 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207657 0xe8 0x1f rfl rfl)
    h.pc code207657 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20765a (o : Ordinary r) (h : Reached r k root 0x20765a) :
    Put r k root 0x20765d 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20765d
    (or_r32_r32_rex_effect_step 0x20765a 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x20765a 0x41 0xc0 (by decide) rfl)
    h.pc code20765a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op20765d (o : Ordinary r) (h : Reached r k root 0x20765d) :
    Put r k root 0x207661 1 (((R r k 9 + 0xe).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207661
    (lea_r32_rex_effect_step 0x20765d 0x41 (by decide) 1 (.base 9 (.d8 0xe)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x20765d 0x41 (by decide) 1 (.base 9 (.d8 0xe)) (by decide) rfl rfl)
    h.pc code20765d rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207661 (o : Ordinary r) (h : Reached r k root 0x207661) :
    Put r k root 0x207663 0 (((R r k 2).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207663
    (mov_r32_r32_effect_step 0x207661 0xd0 rfl)
    (mov_r32_r32_effect_exact 0x207661 0xd0 rfl)
    h.pc code207661 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207663 (o : Ordinary r) (h : Reached r k root 0x207663) :
    Put r k root 0x207665 0 (((R r k 0).setWidth 32 - (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207665
    (sub_r32_r32_effect_step 0x207663 0xc8 rfl)
    (sub_r32_r32_effect_exact 0x207663 0xc8 rfl)
    h.pc code207663 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207665 (o : Ordinary r) (h : Reached r k root 0x207665) :
    Put r k root 0x207668 0 (((R r k 0).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207668
    (shr_r32_imm8_effect_step 0x207665 0xe8 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207665 0xe8 0x1f rfl rfl)
    h.pc code207665 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207668 (o : Ordinary r) (h : Reached r k root 0x207668) :
    Put r k root 0x20766b 8 (((R r k 8).setWidth 32 ||| (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20766b
    (or_r32_r32_rex_effect_step 0x207668 0x41 0xc0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207668 0x41 0xc0 (by decide) rfl)
    h.pc code207668 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op20766b (o : Ordinary r) (h : Reached r k root 0x20766b) :
    Put r k root 0x20766f 11 (((R r k 9 + 0xffffffffffffffec).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20766f
    (lea_r32_rex_effect_step 0x20766b 0x45 (by decide) 3 (.base 9 (.d8 0xec)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x20766b 0x45 (by decide) 3 (.base 9 (.d8 0xec)) (by decide) rfl rfl)
    h.pc code20766b rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op20766f (o : Ordinary r) (h : Reached r k root 0x20766f) :
    Put r k root 0x207672 0 (((R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207672
    (mov_r32_r32_rex_effect_step 0x20766f 0x44 0xd8 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x20766f 0x44 0xd8 (by decide) rfl)
    h.pc code20766f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207672 (o : Ordinary r) (h : Reached r k root 0x207672) :
    Put r k root 0x207675 0 (((R r k 0).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207675
    (shr_r32_imm8_effect_step 0x207672 0xe8 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207672 0xe8 0x1f rfl rfl)
    h.pc code207672 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207675 (o : Ordinary r) (h : Reached r k root 0x207675) :
    Put r k root 0x207678 0 (((R r k 0).setWidth 32 - 0x1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207678
    (sub_r32_imm8_effect_step 0x207675 0xe8 0x1 rfl rfl)
    (sub_r32_imm8_effect_exact 0x207675 0xe8 0x1 rfl rfl)
    h.pc code207675 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207678 (o : Ordinary r) (h : Reached r k root 0x207678) :
    Put r k root 0x20767b 11 (((R r k 11).setWidth 32 &&& (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20767b
    (and_r32_r32_rex_effect_step 0x207678 0x41 0xc3 (by decide) rfl)
    (and_r32_r32_rex_effect_exact 0x207678 0x41 0xc3 (by decide) rfl)
    h.pc code207678 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op20767b (o : Ordinary r) (h : Reached r k root 0x20767b)
    {v : BitVec 8} (eq : R r k 6 + 0x2e = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20767f 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x2e) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x2e) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20767f
    (movzx_r32_m8_effect_step_data 0x20767b 0 (.base 6 (.d8 0x2e)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20767b 0 (.base 6 (.d8 0x2e)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20767b rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20767f (o : Ordinary r) (h : Reached r k root 0x20767f) :
    Put r k root 0x207682 0 (((R r k 0).setWidth 32 >>> 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207682
    (shr_r32_imm8_effect_step 0x20767f 0xe8 0x4 rfl rfl)
    (shr_r32_imm8_effect_exact 0x20767f 0xe8 0x4 rfl rfl)
    h.pc code20767f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207682 (o : Ordinary r) (h : Reached r k root 0x207682) :
    Put r k root 0x207685 1 (((R r k 0 + 0xfffffffffffffffb).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207685
    (lea_r32_effect_step 0x207682 1 (.base 0 (.d8 0xfb)) (by decide) rfl rfl)
    (lea_r32_effect_exact 0x207682 1 (.base 0 (.d8 0xfb)) (by decide) rfl rfl)
    h.pc code207682 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207685 (o : Ordinary r) (h : Reached r k root 0x207685) :
    Put r k root 0x207688 1 (((R r k 1).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207688
    (shr_r32_imm8_effect_step 0x207685 0xe9 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207685 0xe9 0x1f rfl rfl)
    h.pc code207685 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op207688 (o : Ordinary r) (h : Reached r k root 0x207688) :
    Put r k root 0x20768b 8 (((R r k 8).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20768b
    (or_r32_r32_rex_effect_step 0x207688 0x41 0xc8 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207688 0x41 0xc8 (by decide) rfl)
    h.pc code207688 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op20768b (o : Ordinary r) (h : Reached r k root 0x20768b) :
    Put r k root 0x20768e 0 (((R r k 0).setWidth 32 <<< 0x2).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20768e
    (shl_r32_imm8_effect_step 0x20768b 0xe0 0x2 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20768b 0xe0 0x2 rfl rfl)
    h.pc code20768b rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20768e (o : Ordinary r) (h : Reached r k root 0x20768e) :
    Put r k root 0x207691 1 (((R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207691
    (mov_r32_r32_rex_effect_step 0x20768e 0x44 0xd9 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x20768e 0x44 0xd9 (by decide) rfl)
    h.pc code20768e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207691 (o : Ordinary r) (h : Reached r k root 0x207691) :
    Put r k root 0x207693 1 (((R r k 1).setWidth 32 - (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207693
    (sub_r32_r32_effect_step 0x207691 0xc1 rfl)
    (sub_r32_r32_effect_exact 0x207691 0xc1 rfl)
    h.pc code207691 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op207693 (o : Ordinary r) (h : Reached r k root 0x207693) :
    Put r k root 0x207696 1 (((R r k 1).setWidth 32 >>> 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207696
    (shr_r32_imm8_effect_step 0x207693 0xe9 0x1f rfl rfl)
    (shr_r32_imm8_effect_exact 0x207693 0xe9 0x1f rfl rfl)
    h.pc code207693 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op207696 (o : Ordinary r) (h : Reached r k root 0x207696) :
    Put r k root 0x207699 8 (((R r k 8).setWidth 32 ||| (R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207699
    (or_r32_r32_rex_effect_step 0x207696 0x41 0xc8 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x207696 0x41 0xc8 (by decide) rfl)
    h.pc code207696 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

end Net
end JobChannel.HTTPS.Agent.Low
