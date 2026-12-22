import Harness.Proofs.NicSysBar
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.AccImm32.Triple
import X86Proofs.Instructions.Test.Generated.MImm32.Triple
import X86Proofs.Instructions.Xor.Generated.R8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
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

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

theorem op209490 (o : Ordinary r) (h : Reached r k root 0x209490)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209491 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code209490.slice

theorem op209491 (o : Ordinary r) (h : Reached r k root 0x209491) :
    Put r k root 0x209494 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209494
    (mov_r64_r64_effect_step 0x209491 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209491 0x48 0xe5 (by decide) rfl)
    h.pc code209491.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op209494 (o : Ordinary r) (h : Reached r k root 0x209494) :
    Put r k root 0x209496 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209496
    (xor_r32_r32_effect_step 0x209494 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x209494 0xc0 rfl)
    h.pc code209494.slice rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209496 (o : Ordinary r) (h : Reached r k root 0x209496)
    {v : BitVec 32} (eq : 0x62a9d8 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x20949d ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9d8) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9d8) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20949d
    (cmp_m32_imm8_effect_step_data 0x209496 (.rip 0x42153b) (by decide) rfl rfl 0x0)
    (cmp_m32_imm8_effect_exact_data 0x209496 (.rip 0x42153b) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code209496.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op20949d (o : Ordinary r) (h : Reached r k root 0x20949d) :
    Put r k root 0x2094a0 0 (mergeGPR 8 (if cc (stage r k) 5 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094a0
    (setcc_r8_effect_step 0x20949d 5 0xc0 rfl (by decide) (cc (stage r k) 5))
    (setcc_r8_effect_exact 0x20949d 5 0xc0 rfl (by decide) (cc (stage r k) 5))
    ⟨h.pc,rfl⟩ code20949d.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2094a0 (o : Ordinary r) (h : Reached r k root 0x2094a0)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x2094a1 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code2094a0.slice

theorem op2094a1 (o : Ordinary r) (h : Reached r k root 0x2094a1)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code2094a1.slice

theorem op209690 (o : Ordinary r) (h : Reached r k root 0x209690)
    {v : BitVec 32} (eq : 0x62a9d8 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x209697 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9d8) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9d8) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209697
    (cmp_m32_imm8_effect_step_data 0x209690 (.rip 0x421341) (by decide) rfl rfl 0x0)
    (cmp_m32_imm8_effect_exact_data 0x209690 (.rip 0x421341) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code209690.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op209697 (o : Ordinary r) (h : Reached r k root 0x209697) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2096c6 else 0x209699) :=
  cond8 o h 4 0x2d b flag code209697.slice (by decide)

theorem op209699 (o : Ordinary r) (h : Reached r k root 0x209699)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x20969a a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code209699.slice

theorem op20969a (o : Ordinary r) (h : Reached r k root 0x20969a) :
    Put r k root 0x20969d 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20969d
    (mov_r64_r64_effect_step 0x20969a 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20969a 0x48 0xe5 (by decide) rfl)
    h.pc code20969a.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op20969d (o : Ordinary r) (h : Reached r k root 0x20969d)
    {v : BitVec 16} (eq : 0x62a9e8 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x2096a4 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e8) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e8) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2096a4
    (movzx_r32_m16_effect_step_data 0x20969d 0 (.rip 0x421344) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x20969d 0 (.rip 0x421344) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20969d.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2096a4 (o : Ordinary r) (h : Reached r k root 0x2096a4) :
    Put r k root 0x2096a7 1 (((R r k 0).setWidth 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096a7
    (movzx_r32_r8_effect_step 0x2096a4 0xc8 rfl (by decide))
    (movzx_r32_r8_effect_exact 0x2096a4 0xc8 rfl (by decide))
    h.pc code2096a4.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2096a7 (o : Ordinary r) (h : Reached r k root 0x2096a7) :
    Put r k root 0x2096aa 1 (((R r k 1).setWidth 32 <<< 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096aa
    (shl_r32_imm8_effect_step 0x2096a7 0xe1 0x4 rfl rfl)
    (shl_r32_imm8_effect_exact 0x2096a7 0xe1 0x4 rfl rfl)
    h.pc code2096a7.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op2096aa (o : Ordinary r) (h : Reached r k root 0x2096aa) :
    Keep r k root 0x2096af ∧
    cc (stage r (k+1)) 4 = decide ((R r k 0).setWidth 32 &&& 0x100 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096af
    (test_eax_imm32_effect_step 0x2096aa 0x100)
    (test_eax_imm32_effect_exact 0x2096aa 0x100)
    h.pc code2096aa.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 0).setWidth 32 &&& 0x100) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op2096af (o : Ordinary r) (h : Reached r k root 0x2096af) :
    Put r k root 0x2096b2 0 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096b2
    (setcc_r8_effect_step 0x2096af 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x2096af 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code2096af.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2096b2 (o : Ordinary r) (h : Reached r k root 0x2096b2)
    {v : BitVec 32} (eq : R r k 1 + 0x1605000 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x2096bc ∧
    cc (stage r (k+1)) 4 = decide (v &&& 0x1000000 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 1 + 0x1605000) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 1 + 0x1605000) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2096bc
    (test_m32_imm32_effect_step_data 0x2096b2 (.base 1 (.d32 0x1605000)) (by decide) rfl rfl 0x1000000)
    (test_m32_imm32_effect_exact_data 0x2096b2 (.base 1 (.d32 0x1605000)) (by decide) rfl rfl 0x1000000)
    ⟨h.pc,rd.limit,rd⟩ code2096b2.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((memLoad (stage r k).external (R r k 1 + 0x1605000) 32 &&& 0x1000000) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,read,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op2096bc (o : Ordinary r) (h : Reached r k root 0x2096bc) :
    Put r k root 0x2096bf 1 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096bf
    (setcc_r8_effect_step 0x2096bc 4 0xc1 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x2096bc 4 0xc1 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code2096bc.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2096bf (o : Ordinary r) (h : Reached r k root 0x2096bf) :
    Put r k root 0x2096c1 1 (mergeGPR 8 ((R r k 1).setWidth 8 ^^^ (R r k 0).setWidth 8) (R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096c1
    (xor_r8_r8_effect_step 0x2096bf 0xc1 rfl (by decide) (by decide))
    (xor_r8_r8_effect_exact 0x2096bf 0xc1 rfl (by decide) (by decide))
    h.pc code2096bf.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op2096c1 (o : Ordinary r) (h : Reached r k root 0x2096c1) :
    Put r k root 0x2096c4 0 (((R r k 1).setWidth 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096c4
    (movzx_r32_r8_effect_step 0x2096c1 0xc1 rfl (by decide))
    (movzx_r32_r8_effect_exact 0x2096c1 0xc1 rfl (by decide))
    h.pc code2096c1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2096c4 (o : Ordinary r) (h : Reached r k root 0x2096c4)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x2096c5 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code2096c4.slice

theorem op2096c5 (o : Ordinary r) (h : Reached r k root 0x2096c5)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code2096c5.slice

theorem op2096c6 (o : Ordinary r) (h : Reached r k root 0x2096c6) :
    Put r k root 0x2096c8 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096c8
    (xor_r32_r32_effect_step 0x2096c6 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2096c6 0xc0 rfl)
    h.pc code2096c6.slice rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2096c8 (o : Ordinary r) (h : Reached r k root 0x2096c8)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code2096c8.slice

end JobChannel.HTTPS.Agent.Low.NicSys
