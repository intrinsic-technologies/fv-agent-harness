import Harness.Proofs.NetTrace
import Harness.Proofs.NetBytes
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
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

theorem op206685 (o : Ordinary r) (h : Reached r k root 0x206685) :
    Put r k root 0x206688 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206688
    (mov_r64_r64_effect_step 0x206685 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x206685 0x48 0xe5 (by decide) rfl)
    h.pc code206685 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op206689 (o : Ordinary r) (h : Reached r k root 0x206689) :
    Put r k root 0x206690 11 (0xfffffffffffffffe) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206690
    (mov_r64_imm32_effect_step 0x206689 0x49 0xc3 (by decide) rfl rfl 0xfffffffe)
    (mov_r64_imm32_effect_exact 0x206689 0x49 0xc3 (by decide) rfl rfl 0xfffffffe)
    h.pc code206689 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op206690 (o : Ordinary r) (h : Reached r k root 0x206690)
    {v : BitVec 16} (eq : R r k 6 + (R r k 11 <<< 0) + 0x10 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x206696 3 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 11 <<< 0) + 0x10) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 11 <<< 0) + 0x10) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206696
    (movzx_r32_m16_rex_effect_step_data 0x206690 0x42 (by decide) 3 (.sib 6 (some 11) 0 (.d8 0x10)) (by decide) rfl rfl)
    (movzx_r32_m16_rex_effect_exact_data 0x206690 0x42 (by decide) 3 (.sib 6 (some 11) 0 (.d8 0x10)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206690 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op206696 (o : Ordinary r) (h : Reached r k root 0x206696) :
    Put r k root 0x20669a 3 (mergeGPR 16 (((R r k 3).setWidth 16).rotateLeft 8) (R r k 3)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20669a
    (rol_r16_imm8_effect_step 0x206696 0xc3 0x8 rfl rfl)
    (rol_r16_imm8_effect_exact 0x206696 0xc3 0x8 rfl rfl)
    h.pc code206696 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem op20669a (o : Ordinary r) (h : Reached r k root 0x20669a) :
    Put r k root 0x20669d 3 (((R r k 3).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20669d
    (movzx_r32_r16_effect_step 0x20669a 0xdb rfl)
    (movzx_r32_r16_effect_exact 0x20669a 0xdb rfl)
    h.pc code20669a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op20669d (o : Ordinary r) (h : Reached r k root 0x20669d) :
    Put r k root 0x20669f 0 (((R r k 0).setWidth 32 + (R r k 3).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20669f
    (add_r32_r32_effect_step 0x20669d 0xd8 rfl)
    (add_r32_r32_effect_exact 0x20669d 0xd8 rfl)
    h.pc code20669d rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20669f (o : Ordinary r) (h : Reached r k root 0x20669f) :
    Put r k root 0x2066a3 11 (R r k 11 + 0x2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066a3
    (add_r64_imm8_effect_step 0x20669f 0x49 0xc3 0x2 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x20669f 0x49 0xc3 0x2 (by decide) rfl rfl)
    h.pc code20669f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op2066a3 (o : Ordinary r) (h : Reached r k root 0x2066a3) :
    Keep r k root 0x2066a7 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 11) (0x12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066a7
    (cmp_r64_imm8_effect_step 0x2066a3 0x49 0xfb 0x12 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x2066a3 0x49 0xfb 0x12 (by decide) rfl rfl)
    h.pc code2066a3 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2066a9 (o : Ordinary r) (h : Reached r k root 0x2066a9) :
    Keep r k root 0x2066ae ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 32) (0x10000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066ae
    (cmp_eax_imm32_effect_step 0x2066a9 0x10000)
    (cmp_eax_imm32_effect_exact 0x2066a9 0x10000)
    h.pc code2066a9 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2066b0 (o : Ordinary r) (h : Reached r k root 0x2066b0) :
    Put r k root 0x2066b3 11 (((R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066b3
    (mov_r32_r32_rex_effect_step 0x2066b0 0x41 0xc3 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x2066b0 0x41 0xc3 (by decide) rfl)
    h.pc code2066b0 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op2066b3 (o : Ordinary r) (h : Reached r k root 0x2066b3) :
    Put r k root 0x2066b7 11 (((R r k 11).setWidth 32 >>> 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066b7
    (shr_r32_imm8_rex_effect_step 0x2066b3 0x41 0xeb 0x10 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x2066b3 0x41 0xeb 0x10 (by decide) rfl rfl)
    h.pc code2066b3 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem op2066b7 (o : Ordinary r) (h : Reached r k root 0x2066b7) :
    Put r k root 0x2066ba 0 (((R r k 0).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066ba
    (movzx_r32_r16_effect_step 0x2066b7 0xc0 rfl)
    (movzx_r32_r16_effect_exact 0x2066b7 0xc0 rfl)
    h.pc code2066b7 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2066ba (o : Ordinary r) (h : Reached r k root 0x2066ba) :
    Put r k root 0x2066bd 0 (((R r k 0).setWidth 32 + (R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066bd
    (add_r32_r32_rex_effect_step 0x2066ba 0x44 0xd8 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x2066ba 0x44 0xd8 (by decide) rfl)
    h.pc code2066ba rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2066bd (o : Ordinary r) (h : Reached r k root 0x2066bd) :
    Keep r k root 0x2066c2 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 32) (0xffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066c2
    (cmp_eax_imm32_effect_step 0x2066bd 0xffff)
    (cmp_eax_imm32_effect_exact 0x2066bd 0xffff)
    h.pc code2066bd rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2066c4 (o : Ordinary r) (h : Reached r k root 0x2066c4) :
    Keep r k root 0x2066c9 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 32) (0xffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066c9
    (cmp_eax_imm32_effect_step 0x2066c4 0xffff)
    (cmp_eax_imm32_effect_exact 0x2066c4 0xffff)
    h.pc code2066c4 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2066cb (o : Ordinary r) (h : Reached r k root 0x2066cb)
    {v : BitVec 8} (eq : R r k 6 + 0x2e = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2066cf 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x2e) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x2e) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2066cf
    (movzx_r32_m8_effect_step_data 0x2066cb 0 (.base 6 (.d8 0x2e)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x2066cb 0 (.base 6 (.d8 0x2e)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2066cb rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2066cf (o : Ordinary r) (h : Reached r k root 0x2066cf) :
    Keep r k root 0x2066d2 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 32) (0x50) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066d2
    (cmp_r32_imm8_effect_step 0x2066cf 0xf8 0x50 rfl rfl)
    (cmp_r32_imm8_effect_exact 0x2066cf 0xf8 0x50 rfl rfl)
    h.pc code2066cf rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2066d4 (o : Ordinary r) (h : Reached r k root 0x2066d4) :
    Put r k root 0x2066d8 11 (((R r k 1 + 0xffffffffffffffec).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066d8
    (lea_r32_rex_effect_step 0x2066d4 0x44 (by decide) 3 (.base 1 (.d8 0xec)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x2066d4 0x44 (by decide) 3 (.base 1 (.d8 0xec)) (by decide) rfl rfl)
    h.pc code2066d4 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem op2066d8 (o : Ordinary r) (h : Reached r k root 0x2066d8) :
    Put r k root 0x2066db 0 (((R r k 0).setWidth 32 >>> 0x2).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066db
    (shr_r32_imm8_effect_step 0x2066d8 0xe8 0x2 rfl rfl)
    (shr_r32_imm8_effect_exact 0x2066d8 0xe8 0x2 rfl rfl)
    h.pc code2066d8 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2066db (o : Ordinary r) (h : Reached r k root 0x2066db) :
    Put r k root 0x2066de 0 (((R r k 0).setWidth 32 &&& 0xfffffffc).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066de
    (and_r32_imm8_effect_step 0x2066db 0xe0 0xfc rfl rfl)
    (and_r32_imm8_effect_exact 0x2066db 0xe0 0xfc rfl rfl)
    h.pc code2066db rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2066de (o : Ordinary r) (h : Reached r k root 0x2066de) :
    Keep r k root 0x2066e1 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 11).setWidth 32) ((R r k 0).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066e1
    (cmp_r32_r32_rex_effect_step 0x2066de 0x41 0xc3 (by decide) rfl)
    (cmp_r32_r32_rex_effect_exact 0x2066de 0x41 0xc3 (by decide) rfl)
    h.pc code2066de rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op2066e3 (o : Ordinary r) (h : Reached r k root 0x2066e3) :
    Put r k root 0x2066e5 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066e5
    (xor_r32_r32_effect_step 0x2066e3 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2066e3 0xc0 rfl)
    h.pc code2066e3 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2066e8 (o : Ordinary r) (h : Reached r k root 0x2066e8) :
    Put r k root 0x2066ea 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066ea
    (xor_r32_r32_effect_step 0x2066e8 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2066e8 0xc0 rfl)
    h.pc code2066e8 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2066eb (o : Ordinary r) (h : Reached r k root 0x2066eb)
    {v : BitVec 16} (eq : R r k 6 + 0x24 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x2066ef 3 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x24) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x24) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2066ef
    (movzx_r32_m16_effect_step_data 0x2066eb 3 (.base 6 (.d8 0x24)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x2066eb 3 (.base 6 (.d8 0x24)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2066eb rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op2066ef (o : Ordinary r) (h : Reached r k root 0x2066ef) :
    Put r k root 0x2066f3 3 (mergeGPR 16 (((R r k 3).setWidth 16).rotateLeft 8) (R r k 3)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066f3
    (rol_r16_imm8_effect_step 0x2066ef 0xc3 0x8 rfl rfl)
    (rol_r16_imm8_effect_exact 0x2066ef 0xc3 0x8 rfl rfl)
    h.pc code2066ef rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem op2066f3 (o : Ordinary r) (h : Reached r k root 0x2066f3) :
    Put r k root 0x2066f5 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066f5
    (xor_r32_r32_effect_step 0x2066f3 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2066f3 0xc0 rfl)
    h.pc code2066f3 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2066f5 (o : Ordinary r) (h : Reached r k root 0x2066f5)
    {v : BitVec 16} (eq : R r k 7 + 0x14 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Keep r k root 0x2066f9 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 3).setWidth 16) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x14) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x14) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2066f9
    (cmp_r16_m16_effect_step_data 0x2066f5 3 (.base 7 (.d8 0x14)) (by decide) rfl rfl)
    (cmp_r16_m16_effect_exact_data 0x2066f5 3 (.base 7 (.d8 0x14)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2066f5 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 3).setWidth 16) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op2066fb (o : Ordinary r) (h : Reached r k root 0x2066fb) :
    Put r k root 0x2066fe 2 (((R r k 2).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2066fe
    (shl_r32_imm8_effect_step 0x2066fb 0xe2 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2066fb 0xe2 0x8 rfl rfl)
    h.pc code2066fb rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op2066fe (o : Ordinary r) (h : Reached r k root 0x2066fe) :
    Put r k root 0x206701 2 (((R r k 2).setWidth 32 ||| (R r k 9).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206701
    (or_r32_r32_rex_effect_step 0x2066fe 0x44 0xca (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x2066fe 0x44 0xca (by decide) rfl)
    h.pc code2066fe rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op206701 (o : Ordinary r) (h : Reached r k root 0x206701)
    {v : BitVec 16} (eq : R r k 6 + 0x1c = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x206705 7 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x1c) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x1c) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206705
    (movzx_r32_m16_effect_step_data 0x206701 7 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x206701 7 (.base 6 (.d8 0x1c)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206701 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op206705 (o : Ordinary r) (h : Reached r k root 0x206705) :
    Put r k root 0x206709 7 (mergeGPR 16 (((R r k 7).setWidth 16).rotateLeft 8) (R r k 7)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206709
    (rol_r16_imm8_effect_step 0x206705 0xc7 0x8 rfl rfl)
    (rol_r16_imm8_effect_exact 0x206705 0xc7 0x8 rfl rfl)
    h.pc code206705 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op206709 (o : Ordinary r) (h : Reached r k root 0x206709)
    {v : BitVec 16} (eq : R r k 6 + 0x20 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x20670e 9 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x20) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x20) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20670e
    (movzx_r32_m16_rex_effect_step_data 0x206709 0x44 (by decide) 1 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    (movzx_r32_m16_rex_effect_exact_data 0x206709 0x44 (by decide) 1 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206709 rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op20670e (o : Ordinary r) (h : Reached r k root 0x20670e) :
    Put r k root 0x206711 7 (((R r k 7).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206711
    (movzx_r32_r16_effect_step 0x20670e 0xff rfl)
    (movzx_r32_r16_effect_exact 0x20670e 0xff rfl)
    h.pc code20670e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op206711 (o : Ordinary r) (h : Reached r k root 0x206711) :
    Put r k root 0x206715 8 (((R r k 8).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206715
    (shl_r32_imm8_rex_effect_step 0x206711 0x41 0xe0 0x8 (by decide) rfl rfl)
    (shl_r32_imm8_rex_effect_exact 0x206711 0x41 0xe0 0x8 (by decide) rfl rfl)
    h.pc code206711 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op206715 (o : Ordinary r) (h : Reached r k root 0x206715) :
    Put r k root 0x206718 8 (((R r k 8).setWidth 32 ||| (R r k 10).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206718
    (or_r32_r32_rex_effect_step 0x206715 0x45 0xd0 (by decide) rfl)
    (or_r32_r32_rex_effect_exact 0x206715 0x45 0xd0 (by decide) rfl)
    h.pc code206715 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op206718 (o : Ordinary r) (h : Reached r k root 0x206718) :
    Put r k root 0x20671d 9 (mergeGPR 16 (((R r k 9).setWidth 16).rotateLeft 8) (R r k 9)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20671d
    (rol_r16_imm8_rex_effect_step 0x206718 0x41 0xc1 0x8 (by decide) rfl rfl)
    (rol_r16_imm8_rex_effect_exact 0x206718 0x41 0xc1 0x8 (by decide) rfl rfl)
    h.pc code206718 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op20671d (o : Ordinary r) (h : Reached r k root 0x20671d) :
    Put r k root 0x206721 9 (((R r k 9).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206721
    (movzx_r32_r16_rex_effect_step 0x20671d 0x45 (by decide) 0xc9 rfl)
    (movzx_r32_r16_rex_effect_exact 0x20671d 0x45 (by decide) 0xc9 rfl)
    h.pc code20671d rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op206721 (o : Ordinary r) (h : Reached r k root 0x206721) :
    Put r k root 0x206723 1 (((R r k 1).setWidth 32 + (R r k 2).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206723
    (add_r32_r32_effect_step 0x206721 0xd1 rfl)
    (add_r32_r32_effect_exact 0x206721 0xd1 rfl)
    h.pc code206721 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op206723 (o : Ordinary r) (h : Reached r k root 0x206723) :
    Put r k root 0x206726 1 (((R r k 1).setWidth 32 + (R r k 8).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206726
    (add_r32_r32_rex_effect_step 0x206723 0x44 0xc1 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x206723 0x44 0xc1 (by decide) rfl)
    h.pc code206723 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op206726 (o : Ordinary r) (h : Reached r k root 0x206726) :
    Put r k root 0x206728 1 (((R r k 1).setWidth 32 + (R r k 7).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206728
    (add_r32_r32_effect_step 0x206726 0xf9 rfl)
    (add_r32_r32_effect_exact 0x206726 0xf9 rfl)
    h.pc code206726 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op206728 (o : Ordinary r) (h : Reached r k root 0x206728) :
    Put r k root 0x20672b 1 (((R r k 1).setWidth 32 + (R r k 9).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20672b
    (add_r32_r32_rex_effect_step 0x206728 0x44 0xc9 (by decide) rfl)
    (add_r32_r32_rex_effect_exact 0x206728 0x44 0xc9 (by decide) rfl)
    h.pc code206728 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20672b (o : Ordinary r) (h : Reached r k root 0x20672b) :
    Put r k root 0x20672e 1 (((R r k 1).setWidth 32 + 0xfffffff2).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20672e
    (add_r32_imm8_effect_step 0x20672b 0xc1 0xf2 rfl rfl)
    (add_r32_imm8_effect_exact 0x20672b 0xc1 0xf2 rfl rfl)
    h.pc code20672b rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20672e (o : Ordinary r) (h : Reached r k root 0x20672e) :
    Keep r k root 0x206732 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 11).setWidth 32) (0x2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206732
    (cmp_r32_imm8_rex_effect_step 0x20672e 0x41 0xfb 0x2 (by decide) rfl rfl)
    (cmp_r32_imm8_rex_effect_exact 0x20672e 0x41 0xfb 0x2 (by decide) rfl rfl)
    h.pc code20672e rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206734 (o : Ordinary r) (h : Reached r k root 0x206734) :
    Put r k root 0x206737 2 (((R r k 11).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206737
    (mov_r32_r32_rex_effect_step 0x206734 0x44 0xda (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x206734 0x44 0xda (by decide) rfl)
    h.pc code206734 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op206737 (o : Ordinary r) (h : Reached r k root 0x206737) :
    Put r k root 0x206739 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206739
    (xor_r32_r32_effect_step 0x206737 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x206737 0xc0 rfl)
    h.pc code206737 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206739 (o : Ordinary r) (h : Reached r k root 0x206739) :
    Put r k root 0x20673c 7 (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20673c
    (mov_r64_r64_effect_step 0x206739 0x48 0xc7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x206739 0x48 0xc7 (by decide) rfl)
    h.pc code206739 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op20673c (o : Ordinary r) (h : Reached r k root 0x20673c)
    {v : BitVec 16} (eq : R r k 6 + (R r k 0 <<< 0) + 0x22 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x206741 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 0 <<< 0) + 0x22) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 0 <<< 0) + 0x22) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206741
    (movzx_r32_m16_effect_step_data 0x20673c 0 (.sib 6 (some 0) 0 (.d8 0x22)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x20673c 0 (.sib 6 (some 0) 0 (.d8 0x22)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20673c rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206741 (o : Ordinary r) (h : Reached r k root 0x206741) :
    Put r k root 0x206745 0 (mergeGPR 16 (((R r k 0).setWidth 16).rotateLeft 8) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206745
    (rol_r16_imm8_effect_step 0x206741 0xc0 0x8 rfl rfl)
    (rol_r16_imm8_effect_exact 0x206741 0xc0 0x8 rfl rfl)
    h.pc code206741 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206745 (o : Ordinary r) (h : Reached r k root 0x206745) :
    Put r k root 0x206748 0 (((R r k 0).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206748
    (movzx_r32_r16_effect_step 0x206745 0xc0 rfl)
    (movzx_r32_r16_effect_exact 0x206745 0xc0 rfl)
    h.pc code206745 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206748 (o : Ordinary r) (h : Reached r k root 0x206748) :
    Put r k root 0x20674a 1 (((R r k 1).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20674a
    (add_r32_r32_effect_step 0x206748 0xc1 rfl)
    (add_r32_r32_effect_exact 0x206748 0xc1 rfl)
    h.pc code206748 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20674a (o : Ordinary r) (h : Reached r k root 0x20674a) :
    Put r k root 0x20674e 0 (R r k 7 + 0x2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20674e
    (lea_r64_effect_step 0x20674a 0x48 (by decide) 0 (.base 7 (.d8 0x2)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20674a 0x48 (by decide) 0 (.base 7 (.d8 0x2)) (by decide) rfl rfl)
    h.pc code20674a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20674e (o : Ordinary r) (h : Reached r k root 0x20674e) :
    Put r k root 0x206752 7 (R r k 7 + 0x3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206752
    (add_r64_imm8_effect_step 0x20674e 0x48 0xc7 0x3 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x20674e 0x48 0xc7 0x3 (by decide) rfl rfl)
    h.pc code20674e rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op206752 (o : Ordinary r) (h : Reached r k root 0x206752) :
    Keep r k root 0x206755 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 7) (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206755
    (cmp_r64_r64_effect_step 0x206752 0x48 0xd7 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x206752 0x48 0xd7 (by decide) rfl)
    h.pc code206752 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206757 (o : Ordinary r) (h : Reached r k root 0x206757) :
    Keep r k root 0x20675a ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 32) ((R r k 11).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20675a
    (cmp_r32_r32_rex_effect_step 0x206757 0x44 0xd8 (by decide) rfl)
    (cmp_r32_r32_rex_effect_exact 0x206757 0x44 0xd8 (by decide) rfl)
    h.pc code206757 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op20675c (o : Ordinary r) (h : Reached r k root 0x20675c) :
    Put r k root 0x20675e 0 (((R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20675e
    (mov_r32_r32_effect_step 0x20675c 0xc0 rfl)
    (mov_r32_r32_effect_exact 0x20675c 0xc0 rfl)
    h.pc code20675c rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20675e (o : Ordinary r) (h : Reached r k root 0x20675e)
    {v : BitVec 8} (eq : R r k 6 + (R r k 0 <<< 0) + 0x22 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x206763 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + (R r k 0 <<< 0) + 0x22) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + (R r k 0 <<< 0) + 0x22) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206763
    (movzx_r32_m8_effect_step_data 0x20675e 0 (.sib 6 (some 0) 0 (.d8 0x22)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20675e 0 (.sib 6 (some 0) 0 (.d8 0x22)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20675e rfl rfl
  · refine put step o (e.writes.trans (congrArg (BitVec.setWidth 64) read)) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206763 (o : Ordinary r) (h : Reached r k root 0x206763) :
    Put r k root 0x206766 0 (((R r k 0).setWidth 32 <<< 0x8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206766
    (shl_r32_imm8_effect_step 0x206763 0xe0 0x8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x206763 0xe0 0x8 rfl rfl)
    h.pc code206763 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206766 (o : Ordinary r) (h : Reached r k root 0x206766) :
    Put r k root 0x206768 1 (((R r k 1).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206768
    (add_r32_r32_effect_step 0x206766 0xc1 rfl)
    (add_r32_r32_effect_exact 0x206766 0xc1 rfl)
    h.pc code206766 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op206768 (o : Ordinary r) (h : Reached r k root 0x206768) :
    Keep r k root 0x20676e ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 1).setWidth 32) (0x10000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20676e
    (cmp_r32_imm32_effect_step 0x206768 0xf9 0x10000 rfl rfl)
    (cmp_r32_imm32_effect_exact 0x206768 0xf9 0x10000 rfl rfl)
    h.pc code206768 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206770 (o : Ordinary r) (h : Reached r k root 0x206770) :
    Put r k root 0x206772 0 (((R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206772
    (mov_r32_r32_effect_step 0x206770 0xc8 rfl)
    (mov_r32_r32_effect_exact 0x206770 0xc8 rfl)
    h.pc code206770 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op206772 (o : Ordinary r) (h : Reached r k root 0x206772) :
    Put r k root 0x206775 0 (((R r k 0).setWidth 32 >>> 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206775
    (shr_r32_imm8_effect_step 0x206772 0xe8 0x10 rfl rfl)
    (shr_r32_imm8_effect_exact 0x206772 0xe8 0x10 rfl rfl)
    h.pc code206772 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206775 (o : Ordinary r) (h : Reached r k root 0x206775) :
    Put r k root 0x206778 1 (((R r k 1).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206778
    (movzx_r32_r16_effect_step 0x206775 0xc9 rfl)
    (movzx_r32_r16_effect_exact 0x206775 0xc9 rfl)
    h.pc code206775 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op206778 (o : Ordinary r) (h : Reached r k root 0x206778) :
    Put r k root 0x20677a 1 (((R r k 1).setWidth 32 + (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20677a
    (add_r32_r32_effect_step 0x206778 0xc1 rfl)
    (add_r32_r32_effect_exact 0x206778 0xc1 rfl)
    h.pc code206778 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20677a (o : Ordinary r) (h : Reached r k root 0x20677a) :
    Keep r k root 0x206780 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 1).setWidth 32) (0xffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206780
    (cmp_r32_imm32_effect_step 0x20677a 0xf9 0xffff rfl rfl)
    (cmp_r32_imm32_effect_exact 0x20677a 0xf9 0xffff rfl rfl)
    h.pc code20677a rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op206782 (o : Ordinary r) (h : Reached r k root 0x206782) :
    Put r k root 0x206784 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206784
    (xor_r32_r32_effect_step 0x206782 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x206782 0xc0 rfl)
    h.pc code206782 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206784 (o : Ordinary r) (h : Reached r k root 0x206784) :
    Keep r k root 0x20678a ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 1).setWidth 32) (0xffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20678a
    (cmp_r32_imm32_effect_step 0x206784 0xf9 0xffff rfl rfl)
    (cmp_r32_imm32_effect_exact 0x206784 0xf9 0xffff rfl rfl)
    h.pc code206784 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op20678a (o : Ordinary r) (h : Reached r k root 0x20678a) :
    Put r k root 0x20678d 0 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20678d
    (setcc_r8_effect_step 0x20678a 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x20678a 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code20678a rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end Net
end JobChannel.HTTPS.Agent.Low
