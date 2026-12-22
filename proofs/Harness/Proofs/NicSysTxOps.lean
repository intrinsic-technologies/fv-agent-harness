import Harness.Proofs.NicSysBar
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.Imm32.Triple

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

theorem op2094b0 (o : Ordinary r) (h : Reached r k root 0x2094b0)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2094b1 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code2094b0.slice

theorem op2094b1 (o : Ordinary r) (h : Reached r k root 0x2094b1) :
    Put r k root 0x2094b4 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094b4
    (mov_r64_r64_effect_step 0x2094b1 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2094b1 0x48 0xe5 (by decide) rfl)
    h.pc code2094b1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op2094b4 (o : Ordinary r) (h : Reached r k root 0x2094b4)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2094b5 a (R r k 3) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x53 (by unfold PushOpcode; decide) code2094b4.slice

theorem op2094b5 (o : Ordinary r) (h : Reached r k root 0x2094b5)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2094b6 a (R r k 0) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x50 (by unfold PushOpcode; decide) code2094b5.slice

theorem op2094b6 (o : Ordinary r) (h : Reached r k root 0x2094b6)
    {v : BitVec 32} (eq : R r k 7 + 0x2c0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x2094bd ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x2c0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x2c0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2094bd
    (cmp_m32_imm8_effect_step_data 0x2094b6 (.base 7 (.d32 0x2c0)) (by decide) rfl rfl 0x0)
    (cmp_m32_imm8_effect_exact_data 0x2094b6 (.base 7 (.d32 0x2c0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code2094b6.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op2094bd (o : Ordinary r) (h : Reached r k root 0x2094bd) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2095a8 else 0x2094c3) :=
  cond32 o h 4 0xe5 b flag code2094bd.slice (by decide)

theorem op2094c3 (o : Ordinary r) (h : Reached r k root 0x2094c3)
    {v : BitVec 32} (eq : 0x62a9d8 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x2094ca ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9d8) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9d8) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2094ca
    (cmp_m32_imm8_effect_step_data 0x2094c3 (.rip 0x42150e) (by decide) rfl rfl 0x0)
    (cmp_m32_imm8_effect_exact_data 0x2094c3 (.rip 0x42150e) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code2094c3.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op2094ca (o : Ordinary r) (h : Reached r k root 0x2094ca) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2095b1 else 0x2094d0) :=
  cond32 o h 4 0xe1 b flag code2094ca.slice (by decide)

theorem op2094d0 (o : Ordinary r) (h : Reached r k root 0x2094d0) :
    Put r k root 0x2094d3 3 (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094d3
    (mov_r64_r64_effect_step 0x2094d0 0x48 0xd3 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2094d0 0x48 0xd3 (by decide) rfl)
    h.pc code2094d0.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op2094d3 (o : Ordinary r) (h : Reached r k root 0x2094d3) :
    Put r k root 0x2094da 1 (R r k 2 + 0xfffffffffffffa15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094da
    (lea_r64_effect_step 0x2094d3 0x48 (by decide) 1 (.base 2 (.d32 0xfffffa15)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x2094d3 0x48 (by decide) 1 (.base 2 (.d32 0xfffffa15)) (by decide) rfl rfl)
    h.pc code2094d3.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2094da (o : Ordinary r) (h : Reached r k root 0x2094da) :
    Put r k root 0x2094e1 0 (0xffffffffffffffea) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094e1
    (mov_r64_imm32_effect_step 0x2094da 0x48 0xc0 (by decide) rfl rfl 0xffffffea)
    (mov_r64_imm32_effect_exact 0x2094da 0x48 0xc0 (by decide) rfl rfl 0xffffffea)
    h.pc code2094da.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2094e1 (o : Ordinary r) (h : Reached r k root 0x2094e1) :
    Keep r k root 0x2094e8 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 1) (0xfffffffffffffa4b) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094e8
    (cmp_r64_imm32_effect_step 0x2094e1 0x48 0xf9 0xfffffa4b (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x2094e1 0x48 0xf9 0xfffffa4b (by decide) rfl rfl)
    h.pc code2094e1.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 1) (0xfffffffffffffa4b)
  exact exactFlags e.flags

theorem op2094e8 (o : Ordinary r) (h : Reached r k root 0x2094e8) (b : Bool)
    (flag : cc (stage r k) 2 = b) : Keep r k root (if b then 0x2095b8 else 0x2094ee) :=
  cond32 o h 2 0xca b flag code2094e8.slice (by decide)

theorem op2094ee (o : Ordinary r) (h : Reached r k root 0x2094ee) :
    Put r k root 0x2094f1 2 (R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094f1
    (mov_r64_r64_effect_step 0x2094ee 0x48 0xf2 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2094ee 0x48 0xf2 (by decide) rfl)
    h.pc code2094ee.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op2094f1 (o : Ordinary r) (h : Reached r k root 0x2094f1) :
    Put r k root 0x2094f6 6 (0x1620000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094f6
    (mov_r32_imm32_effect_step 0x2094f1 0xbe (by unfold MovImmOpcode; decide) 0x1620000)
    (mov_r32_imm32_effect_exact 0x2094f1 0xbe (by unfold MovImmOpcode; decide) 0x1620000)
    h.pc code2094f1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op2094f6 (o : Ordinary r) (h : Reached r k root 0x2094f6) :
    Put r k root 0x2094f9 1 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2094f9
    (mov_r64_r64_effect_step 0x2094f6 0x48 0xd9 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2094f6 0x48 0xd9 (by decide) rfl)
    h.pc code2094f6.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2094f9 (o : Ordinary r) (h : Reached r k root 0x2094f9)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x205970 a 0x2094fe ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffc472 code2094f9.slice (by decide)

theorem op2094fe (o : Ordinary r) (h : Reached r k root 0x2094fe) :
    Put r k root 0x209501 1 (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209501
    (mov_r64_r64_effect_step 0x2094fe 0x48 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2094fe 0x48 0xc1 (by decide) rfl)
    h.pc code2094fe.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209501 (o : Ordinary r) (h : Reached r k root 0x209501) :
    Put r k root 0x209508 0 (0xfffffffffffffff2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209508
    (mov_r64_imm32_effect_step 0x209501 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x209501 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc code209501.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209508 (o : Ordinary r) (h : Reached r k root 0x209508) :
    Keep r k root 0x20950b ∧
    cc (stage r (k+1)) 4 = decide (R r k 1 &&& R r k 1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20950b
    (test_r64_r64_effect_step 0x209508 0x48 0xc9 (by decide) rfl)
    (test_r64_r64_effect_exact 0x209508 0x48 0xc9 (by decide) rfl)
    h.pc code209508.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((R r k 1 &&& R r k 1) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20950b (o : Ordinary r) (h : Reached r k root 0x20950b) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x2095b8 else 0x209511) :=
  cond32 o h 5 0xa7 b flag code20950b.slice (by decide)

theorem op209511 (o : Ordinary r) (h : Reached r k root 0x209511) :
    Put r k root 0x209516 7 (0x62a9c0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209516
    (mov_r32_imm32_effect_step 0x209511 0xbf (by unfold MovImmOpcode; decide) 0x62a9c0)
    (mov_r32_imm32_effect_exact 0x209511 0xbf (by unfold MovImmOpcode; decide) 0x62a9c0)
    h.pc code209511.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op209516 (o : Ordinary r) (h : Reached r k root 0x209516) :
    Put r k root 0x20951b 6 (0x1620000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20951b
    (mov_r32_imm32_effect_step 0x209516 0xbe (by unfold MovImmOpcode; decide) 0x1620000)
    (mov_r32_imm32_effect_exact 0x209516 0xbe (by unfold MovImmOpcode; decide) 0x1620000)
    h.pc code209516.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20951b (o : Ordinary r) (h : Reached r k root 0x20951b) :
    Put r k root 0x20951e 2 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20951e
    (mov_r64_r64_effect_step 0x20951b 0x48 0xda (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20951b 0x48 0xda (by decide) rfl)
    h.pc code20951b.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20951e (o : Ordinary r) (h : Reached r k root 0x20951e)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x206520 a 0x209523 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffcffd code20951e.slice (by decide)

theorem op209523 (o : Ordinary r) (h : Reached r k root 0x209523) :
    Keep r k root 0x209526 ∧
    cc (stage r (k+1)) 4 = decide (R r k 0 &&& R r k 0 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209526
    (test_r64_r64_effect_step 0x209523 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x209523 0x48 0xc0 (by decide) rfl)
    h.pc code209523.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((R r k 0 &&& R r k 0) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209526 (o : Ordinary r) (h : Reached r k root 0x209526) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2095bf else 0x20952c) :=
  cond32 o h 4 0x93 b flag code209526.slice (by decide)

theorem op20952c (o : Ordinary r) (h : Reached r k root 0x20952c) :
    Put r k root 0x20952f 7 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20952f
    (mov_r64_r64_effect_step 0x20952c 0x48 0xdf (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20952c 0x48 0xdf (by decide) rfl)
    h.pc code20952c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op20952f (o : Ordinary r) (h : Reached r k root 0x20952f)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2077e0 a 0x209534 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffe2ac code20952f.slice (by decide)

theorem op209534 (o : Ordinary r) (h : Reached r k root 0x209534) :
    Keep r k root 0x209537 ∧
    cc (stage r (k+1)) 4 = decide (R r k 0 &&& R r k 0 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209537
    (test_r64_r64_effect_step 0x209534 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x209534 0x48 0xc0 (by decide) rfl)
    h.pc code209534.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((R r k 0 &&& R r k 0) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209537 (o : Ordinary r) (h : Reached r k root 0x209537) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2095c8 else 0x20953d) :=
  cond32 o h 4 0x8b b flag code209537.slice (by decide)

theorem op20953d (o : Ordinary r) (h : Reached r k root 0x20953d)
    {v : BitVec 8} (eq : 0x62a9e6 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209544 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e6) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e6) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209544
    (movzx_r32_m8_effect_step_data 0x20953d 0 (.rip 0x4214a2) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20953d 0 (.rip 0x4214a2) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20953d.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209544 (o : Ordinary r) (h : Reached r k root 0x209544) :
    Put r k root 0x209547 0 (((R r k 0).setWidth 32 <<< 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209547
    (shl_r32_imm8_effect_step 0x209544 0xe0 0x4 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209544 0xe0 0x4 rfl rfl)
    h.pc code209544.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209547 (o : Ordinary r) (h : Reached r k root 0x209547)
    (eq : R r k 0 + 0x1604004 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209551 a (0x0#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + 0x1604004) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209551 (0x0#32) wr
    (mov_m32_imm32_effect_step_data 0x209547 (.base 0 (.d32 0x1604004)) (by decide) rfl rfl 0x0)
    (mov_m32_imm32_effect_exact_data 0x209547 (.base 0 (.d32 0x1604004)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code209547.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209551 (o : Ordinary r) (h : Reached r k root 0x209551)
    (eq : R r k 0 + 0x1604008 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x20955b a (0x1620000#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + 0x1604008) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20955b (0x1620000#32) wr
    (mov_m32_imm32_effect_step_data 0x209551 (.base 0 (.d32 0x1604008)) (by decide) rfl rfl 0x1620000)
    (mov_m32_imm32_effect_exact_data 0x209551 (.base 0 (.d32 0x1604008)) (by decide) rfl rfl 0x1620000)
    ⟨h.pc,wr.valid root⟩ code209551.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op20955b (o : Ordinary r) (h : Reached r k root 0x20955b)
    (eq : R r k 0 + 0x160400c = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209565 a (0x0#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + 0x160400c) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209565 (0x0#32) wr
    (mov_m32_imm32_effect_step_data 0x20955b (.base 0 (.d32 0x160400c)) (by decide) rfl rfl 0x0)
    (mov_m32_imm32_effect_exact_data 0x20955b (.base 0 (.d32 0x160400c)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20955b.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209565 (o : Ordinary r) (h : Reached r k root 0x209565)
    {v : BitVec 16} (eq : 0x62a9e6 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x20956c 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e6) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e6) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20956c
    (movzx_r32_m16_effect_step_data 0x209565 1 (.rip 0x42147a) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x209565 1 (.rip 0x42147a) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209565.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20956c (o : Ordinary r) (h : Reached r k root 0x20956c) :
    Put r k root 0x209572 1 (((R r k 1).setWidth 32 &&& 0x100).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209572
    (and_r32_imm32_effect_step 0x20956c 0xe1 0x100 rfl rfl)
    (and_r32_imm32_effect_exact 0x20956c 0xe1 0x100 rfl rfl)
    h.pc code20956c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209572 (o : Ordinary r) (h : Reached r k root 0x209572) :
    Put r k root 0x209575 1 (((R r k 1).setWidth 32 <<< 0x10).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209575
    (shl_r32_imm8_effect_step 0x209572 0xe1 0x10 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209572 0xe1 0x10 rfl rfl)
    h.pc code209572.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209575 (o : Ordinary r) (h : Reached r k root 0x209575) :
    Put r k root 0x209577 1 (((R r k 1).setWidth 32 ||| (R r k 3).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209577
    (or_r32_r32_effect_step 0x209575 0xd9 rfl)
    (or_r32_r32_effect_exact 0x209575 0xd9 rfl)
    h.pc code209575.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209577 (o : Ordinary r) (h : Reached r k root 0x209577) :
    Put r k root 0x20957d 1 (((R r k 1).setWidth 32 ^^^ 0x1d000000).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20957d
    (xor_r32_imm32_effect_step 0x209577 0xf1 0x1d000000 rfl rfl)
    (xor_r32_imm32_effect_exact 0x209577 0xf1 0x1d000000 rfl rfl)
    h.pc code209577.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20957d (o : Ordinary r) (h : Reached r k root 0x20957d)
    (eq : R r k 0 + 0x1604000 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209583 a ((R r k 1).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + 0x1604000) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209583 ((R r k 1).setWidth 32) wr
    (mov_m32_r32_low_effect_step_data 0x20957d 1 (.base 0 (.d32 0x1604000)) (by decide) rfl rfl)
    (mov_m32_r32_low_effect_exact_data 0x20957d 1 (.base 0 (.d32 0x1604000)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code20957d.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32R32LowEffect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209583 (o : Ordinary r) (h : Reached r k root 0x209583)
    {v : BitVec 16} (eq : 0x62a9e6 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x20958a 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e6) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e6) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20958a
    (movzx_r32_m16_effect_step_data 0x209583 0 (.rip 0x42145c) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x209583 0 (.rip 0x42145c) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209583.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20958a (o : Ordinary r) (h : Reached r k root 0x20958a) :
    Put r k root 0x20958c 0 (((R r k 0).setWidth 32 + 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20958c
    (inc_r32_effect_step 0x20958a 0xc0 rfl rfl)
    (inc_r32_effect_exact 0x20958a 0xc0 rfl rfl)
    h.pc code20958a.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20958c (o : Ordinary r) (h : Reached r k root 0x20958c)
    (eq : 0x62a9e6 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209593 a ((R r k 0).setWidth 16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (0x62a9e6) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209593 ((R r k 0).setWidth 16) wr
    (mov_m16_r16_effect_step_data 0x20958c 0 (.rip 0x421453) (by decide) rfl rfl)
    (mov_m16_r16_effect_exact_data 0x20958c 0 (.rip 0x421453) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code20958c.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209593 (o : Ordinary r) (h : Reached r k root 0x209593) :
    Put r k root 0x209596 0 (((R r k 0).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209596
    (movzx_r32_r16_effect_step 0x209593 0xc0 rfl)
    (movzx_r32_r16_effect_exact 0x209593 0xc0 rfl)
    h.pc code209593.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209596 (o : Ordinary r) (h : Reached r k root 0x209596) :
    Put r k root 0x20959b 1 (0xa8001040) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20959b
    (mov_r32_imm32_effect_step 0x209596 0xb9 (by unfold MovImmOpcode; decide) 0xa8001040)
    (mov_r32_imm32_effect_exact 0x209596 0xb9 (by unfold MovImmOpcode; decide) 0xa8001040)
    h.pc code209596.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20959b (o : Ordinary r) (h : Reached r k root 0x20959b)
    (eq : R r k 1 + 0 = a) (bar : Bar a) (map : BarMap r k a) :
    Written r k root 0x20959d a ((R r k 0).setWidth 32) :=
  ringBar o h (.base 1 .none) (by decide) rfl rfl 0 code20959b.slice eq bar map

theorem op20959d (o : Ordinary r) (h : Reached r k root 0x20959d) :
    Put r k root 0x2095a0 7 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095a0
    (mov_r64_r64_effect_step 0x20959d 0x48 0xdf (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20959d 0x48 0xdf (by decide) rfl)
    h.pc code20959d.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op2095a0 (o : Ordinary r) (h : Reached r k root 0x2095a0) :
    Put r k root 0x2095a4 4 (R r k 4 + 0x8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095a4
    (add_r64_imm8_effect_step 0x2095a0 0x48 0xc4 0x8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x2095a0 0x48 0xc4 0x8 (by decide) rfl rfl)
    h.pc code2095a0.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op2095a4 (o : Ordinary r) (h : Reached r k root 0x2095a4)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x2095a5 sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code2095a4.slice

theorem op2095a5 (o : Ordinary r) (h : Reached r k root 0x2095a5)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x2095a6 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code2095a5.slice

theorem op2095a6 (o : Ordinary r) (h : Reached r k root 0x2095a6) :
    Keep r k root 0x2095e0 :=
  jump8 o h 0x38 code2095a6.slice (by decide)

theorem op2095a8 (o : Ordinary r) (h : Reached r k root 0x2095a8) :
    Put r k root 0x2095af 0 (0xffffffffffffffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095af
    (mov_r64_imm32_effect_step 0x2095a8 0x48 0xc0 (by decide) rfl rfl 0xffffffff)
    (mov_r64_imm32_effect_exact 0x2095a8 0x48 0xc0 (by decide) rfl rfl 0xffffffff)
    h.pc code2095a8.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2095af (o : Ordinary r) (h : Reached r k root 0x2095af) :
    Keep r k root 0x2095b8 :=
  jump8 o h 0x7 code2095af.slice (by decide)

theorem op2095b1 (o : Ordinary r) (h : Reached r k root 0x2095b1) :
    Put r k root 0x2095b8 0 (0xfffffffffffffffb) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095b8
    (mov_r64_imm32_effect_step 0x2095b1 0x48 0xc0 (by decide) rfl rfl 0xfffffffb)
    (mov_r64_imm32_effect_exact 0x2095b1 0x48 0xc0 (by decide) rfl rfl 0xfffffffb)
    h.pc code2095b1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2095b8 (o : Ordinary r) (h : Reached r k root 0x2095b8) :
    Put r k root 0x2095bc 4 (R r k 4 + 0x8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095bc
    (add_r64_imm8_effect_step 0x2095b8 0x48 0xc4 0x8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x2095b8 0x48 0xc4 0x8 (by decide) rfl rfl)
    h.pc code2095b8.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op2095bc (o : Ordinary r) (h : Reached r k root 0x2095bc)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x2095bd sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code2095bc.slice

theorem op2095bd (o : Ordinary r) (h : Reached r k root 0x2095bd)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x2095be sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code2095bd.slice

theorem op2095be (o : Ordinary r) (h : Reached r k root 0x2095be)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code2095be.slice

theorem op2095bf (o : Ordinary r) (h : Reached r k root 0x2095bf) :
    Put r k root 0x2095c6 0 (0xfffffffffffffff3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095c6
    (mov_r64_imm32_effect_step 0x2095bf 0x48 0xc0 (by decide) rfl rfl 0xfffffff3)
    (mov_r64_imm32_effect_exact 0x2095bf 0x48 0xc0 (by decide) rfl rfl 0xfffffff3)
    h.pc code2095bf.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2095c6 (o : Ordinary r) (h : Reached r k root 0x2095c6) :
    Keep r k root 0x2095b8 :=
  jump8 o h 0xf0 code2095c6.slice (by decide)

theorem op2095c8 (o : Ordinary r) (h : Reached r k root 0x2095c8) :
    Put r k root 0x2095cf 0 (0xffffffffffffffe4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095cf
    (mov_r64_imm32_effect_step 0x2095c8 0x48 0xc0 (by decide) rfl rfl 0xffffffe4)
    (mov_r64_imm32_effect_exact 0x2095c8 0x48 0xc0 (by decide) rfl rfl 0xffffffe4)
    h.pc code2095c8.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2095cf (o : Ordinary r) (h : Reached r k root 0x2095cf) :
    Keep r k root 0x2095b8 :=
  jump8 o h 0xe7 code2095cf.slice (by decide)

end JobChannel.HTTPS.Agent.Low.NicSys
