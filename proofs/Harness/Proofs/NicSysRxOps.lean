import Harness.Proofs.NicSysBar
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Test.Generated.AccImm32.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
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

theorem op2096d0 (o : Ordinary r) (h : Reached r k root 0x2096d0)
    {v : BitVec 32} (eq : R r k 7 + 0x2c0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x2096d7 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x2c0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x2c0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2096d7
    (cmp_m32_imm8_effect_step_data 0x2096d0 (.base 7 (.d32 0x2c0)) (by decide) rfl rfl 0x0)
    (cmp_m32_imm8_effect_exact_data 0x2096d0 (.base 7 (.d32 0x2c0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code2096d0.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op2096d7 (o : Ordinary r) (h : Reached r k root 0x2096d7) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2097f5 else 0x2096dd) :=
  cond32 o h 4 0x118 b flag code2096d7.slice (by decide)

theorem op2096dd (o : Ordinary r) (h : Reached r k root 0x2096dd) :
    Put r k root 0x2096e4 0 (0xfffffffffffffffb) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096e4
    (mov_r64_imm32_effect_step 0x2096dd 0x48 0xc0 (by decide) rfl rfl 0xfffffffb)
    (mov_r64_imm32_effect_exact 0x2096dd 0x48 0xc0 (by decide) rfl rfl 0xfffffffb)
    h.pc code2096dd.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2096e4 (o : Ordinary r) (h : Reached r k root 0x2096e4)
    {v : BitVec 32} (eq : 0x62a9d8 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Keep r k root 0x2096eb ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9d8) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9d8) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2096eb
    (cmp_m32_imm8_effect_step_data 0x2096e4 (.rip 0x4212ed) (by decide) rfl rfl 0x0)
    (cmp_m32_imm8_effect_exact_data 0x2096e4 (.rip 0x4212ed) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code2096e4.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op2096eb (o : Ordinary r) (h : Reached r k root 0x2096eb) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2097fc else 0x2096f1) :=
  cond32 o h 4 0x10b b flag code2096eb.slice (by decide)

theorem op2096f1 (o : Ordinary r) (h : Reached r k root 0x2096f1)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2096f2 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code2096f1.slice

theorem op2096f2 (o : Ordinary r) (h : Reached r k root 0x2096f2) :
    Put r k root 0x2096f5 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2096f5
    (mov_r64_r64_effect_step 0x2096f2 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2096f2 0x48 0xe5 (by decide) rfl)
    h.pc code2096f2.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op2096f5 (o : Ordinary r) (h : Reached r k root 0x2096f5)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2096f7 a (R r k 15) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x57 (by unfold PushOpcode; decide) code2096f5.slice

theorem op2096f7 (o : Ordinary r) (h : Reached r k root 0x2096f7)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2096f9 a (R r k 14) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x56 (by unfold PushOpcode; decide) code2096f7.slice

theorem op2096f9 (o : Ordinary r) (h : Reached r k root 0x2096f9)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2096fb a (R r k 13) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x55 (by unfold PushOpcode; decide) code2096f9.slice

theorem op2096fb (o : Ordinary r) (h : Reached r k root 0x2096fb)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2096fd a (R r k 12) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x54 (by unfold PushOpcode; decide) code2096fb.slice

theorem op2096fd (o : Ordinary r) (h : Reached r k root 0x2096fd)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2096fe a (R r k 3) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x53 (by unfold PushOpcode; decide) code2096fd.slice

theorem op2096fe (o : Ordinary r) (h : Reached r k root 0x2096fe) :
    Put r k root 0x209702 4 (R r k 4 - 0x18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209702
    (sub_r64_imm8_effect_step 0x2096fe 0x48 0xec 0x18 (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact 0x2096fe 0x48 0xec 0x18 (by decide) rfl rfl)
    h.pc code2096fe.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op209702 (o : Ordinary r) (h : Reached r k root 0x209702)
    {v : BitVec 16} (eq : 0x62a9e8 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x209709 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e8) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e8) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209709
    (movzx_r32_m16_effect_step_data 0x209702 0 (.rip 0x4212df) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x209702 0 (.rip 0x4212df) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209702.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209709 (o : Ordinary r) (h : Reached r k root 0x209709) :
    Put r k root 0x20970c 1 (((R r k 0).setWidth 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20970c
    (movzx_r32_r8_effect_step 0x209709 0xc8 rfl (by decide))
    (movzx_r32_r8_effect_exact 0x209709 0xc8 rfl (by decide))
    h.pc code209709.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20970c (o : Ordinary r) (h : Reached r k root 0x20970c) :
    Put r k root 0x20970f 1 (((R r k 1).setWidth 32 <<< 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20970f
    (shl_r32_imm8_effect_step 0x20970c 0xe1 0x4 rfl rfl)
    (shl_r32_imm8_effect_exact 0x20970c 0xe1 0x4 rfl rfl)
    h.pc code20970c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20970f (o : Ordinary r) (h : Reached r k root 0x20970f)
    {v : BitVec 32} (eq : R r k 1 + 0x1605000 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x209715 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 1 + 0x1605000) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 1 + 0x1605000) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209715
    (mov_r32_m32_low_effect_step_data 0x20970f 1 (.base 1 (.d32 0x1605000)) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x20970f 1 (.base 1 (.d32 0x1605000)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20970f.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209715 (o : Ordinary r) (h : Reached r k root 0x209715) :
    Keep r k root 0x20971a ∧
    cc (stage r (k+1)) 4 = decide ((R r k 0).setWidth 32 &&& 0x100 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20971a
    (test_eax_imm32_effect_step 0x209715 0x100)
    (test_eax_imm32_effect_exact 0x209715 0x100)
    h.pc code209715.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 0).setWidth 32 &&& 0x100) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20971a (o : Ordinary r) (h : Reached r k root 0x20971a) :
    Put r k root 0x20971d 0 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20971d
    (setcc_r8_effect_step 0x20971a 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x20971a 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code20971a.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20971d (o : Ordinary r) (h : Reached r k root 0x20971d) :
    Put r k root 0x209720 1 (((R r k 1).setWidth 32 >>> 0x18).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209720
    (shr_r32_imm8_effect_step 0x20971d 0xe9 0x18 rfl rfl)
    (shr_r32_imm8_effect_exact 0x20971d 0xe9 0x18 rfl rfl)
    h.pc code20971d.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209720 (o : Ordinary r) (h : Reached r k root 0x209720) :
    Put r k root 0x209723 1 (((R r k 1).setWidth 32 &&& 0x1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209723
    (and_r32_imm8_effect_step 0x209720 0xe1 0x1 rfl rfl)
    (and_r32_imm8_effect_exact 0x209720 0xe1 0x1 rfl rfl)
    h.pc code209720.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209723 (o : Ordinary r) (h : Reached r k root 0x209723) :
    Put r k root 0x209725 1 (mergeGPR 8 ((R r k 1).setWidth 8 ^^^ (R r k 0).setWidth 8) (R r k 1)) ∧
    cc (stage r (k+1)) 4 = decide ((R r k 1).setWidth 8 ^^^ (R r k 0).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209725
    (xor_r8_r8_effect_step 0x209723 0xc1 rfl (by decide) (by decide))
    (xor_r8_r8_effect_exact 0x209723 0xc1 rfl (by decide) (by decide))
    h.pc code209723.slice rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 1).setWidth 8 ^^^ (R r k 0).setWidth 8) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209725 (o : Ordinary r) (h : Reached r k root 0x209725) :
    Put r k root 0x20972c 0 (0xfffffffffffffff5) ∧
    ∀ j, cc (stage r (k+1)) j = cc (stage r k) j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20972c
    (mov_r64_imm32_effect_step 0x209725 0x48 0xc0 (by decide) rfl rfl 0xfffffff5)
    (mov_r64_imm32_effect_exact 0x209725 0x48 0xc0 (by decide) rfl rfl 0xfffffff5)
    h.pc code209725.slice rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  intro j
  change cc t j = _
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op20972c (o : Ordinary r) (h : Reached r k root 0x20972c) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x20988f else 0x209732) :=
  cond32 o h 5 0x15d b flag code20972c.slice (by decide)

theorem op209732 (o : Ordinary r) (h : Reached r k root 0x209732) :
    Put r k root 0x209738 13 (0x1605000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209738
    (mov_r32_imm32_rex_effect_step 0x209732 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1605000)
    (mov_r32_imm32_rex_effect_exact 0x209732 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1605000)
    h.pc code209732.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op209738 (o : Ordinary r) (h : Reached r k root 0x209738)
    {v : BitVec 8} (eq : 0x62a9e8 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x20973f 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e8) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e8) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20973f
    (movzx_r32_m8_effect_step_data 0x209738 0 (.rip 0x4212a9) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x209738 0 (.rip 0x4212a9) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209738.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20973f (o : Ordinary r) (h : Reached r k root 0x20973f) :
    Put r k root 0x209741 1 (((R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209741
    (mov_r32_r32_effect_step 0x20973f 0xc1 rfl)
    (mov_r32_r32_effect_exact 0x20973f 0xc1 rfl)
    h.pc code20973f.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209741 (o : Ordinary r) (h : Reached r k root 0x209741) :
    Put r k root 0x209744 1 (((R r k 1).setWidth 32 <<< 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209744
    (shl_r32_imm8_effect_step 0x209741 0xe1 0x4 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209741 0xe1 0x4 rfl rfl)
    h.pc code209741.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209744 (o : Ordinary r) (h : Reached r k root 0x209744)
    {v : BitVec 16} (eq : R r k 13 + (R r k 1 <<< 0) + 0x6 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x20974a 14 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 13 + (R r k 1 <<< 0) + 0x6) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 13 + (R r k 1 <<< 0) + 0x6) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20974a
    (movzx_r32_m16_rex_effect_step_data 0x209744 0x45 (by decide) 6 (.sib 13 (some 1) 0 (.d8 0x6)) (by decide) rfl rfl)
    (movzx_r32_m16_rex_effect_exact_data 0x209744 0x45 (by decide) 6 (.sib 13 (some 1) 0 (.d8 0x6)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209744.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op20974a (o : Ordinary r) (h : Reached r k root 0x20974a)
    {v : BitVec 16} (eq : R r k 13 + (R r k 1 <<< 0) + 0x4 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x209750 3 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 13 + (R r k 1 <<< 0) + 0x4) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 13 + (R r k 1 <<< 0) + 0x4) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209750
    (movzx_r32_m16_rex_effect_step_data 0x20974a 0x41 (by decide) 3 (.sib 13 (some 1) 0 (.d8 0x4)) (by decide) rfl rfl)
    (movzx_r32_m16_rex_effect_exact_data 0x20974a 0x41 (by decide) 3 (.sib 13 (some 1) 0 (.d8 0x4)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20974a.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op209750 (o : Ordinary r) (h : Reached r k root 0x209750)
    {v : BitVec 8} (eq : R r k 13 + (R r k 1 <<< 0) + 0xe = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209756 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 13 + (R r k 1 <<< 0) + 0xe) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 13 + (R r k 1 <<< 0) + 0xe) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209756
    (movzx_r32_m8_rex_effect_step_data 0x209750 0x41 (by decide) 1 (.sib 13 (some 1) 0 (.d8 0xe)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x209750 0x41 (by decide) 1 (.sib 13 (some 1) 0 (.d8 0xe)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209750.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209756 (o : Ordinary r) (h : Reached r k root 0x209756) :
    Keep r k root 0x20975a ∧
    flags (stage r (k+1)) = cmpSpec (R r k 14) (0x1f) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20975a
    (cmp_r64_imm8_effect_step 0x209756 0x49 0xfe 0x1f (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x209756 0x49 0xfe 0x1f (by decide) rfl rfl)
    h.pc code209756.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 14) (0x1f)
  exact exactFlags e.flags

theorem op20975a (o : Ordinary r) (h : Reached r k root 0x20975a) (b : Bool)
    (flag : cc (stage r k) 7 = b) : Keep r k root (if b then 0x2097fd else 0x209760) :=
  cond32 o h 7 0x9d b flag code20975a.slice (by decide)

theorem op209760 (o : Ordinary r) (h : Reached r k root 0x209760) :
    Keep r k root 0x209763 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 3).setWidth 16 &&& (R r k 3).setWidth 16 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209763
    (test_r16_r16_effect_step 0x209760 0xdb rfl)
    (test_r16_r16_effect_exact 0x209760 0xdb rfl)
    h.pc code209760.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 3).setWidth 16 &&& (R r k 3).setWidth 16) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209763 (o : Ordinary r) (h : Reached r k root 0x209763) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x2097fd else 0x209769) :=
  cond32 o h 4 0x94 b flag code209763.slice (by decide)

theorem op209769 (o : Ordinary r) (h : Reached r k root 0x209769) :
    Put r k root 0x20976d 8 (((R r k 1 + (R r k 3 <<< 0) + 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20976d
    (lea_r32_rex_effect_step 0x209769 0x44 (by decide) 0 (.sib 1 (some 3) 0 .none) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x209769 0x44 (by decide) 0 (.sib 1 (some 3) 0 .none) (by decide) rfl rfl)
    h.pc code209769.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op20976d (o : Ordinary r) (h : Reached r k root 0x20976d) :
    Keep r k root 0x209774 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 8).setWidth 32) (0x801) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209774
    (cmp_r32_imm32_rex_effect_step 0x20976d 0x41 0xf8 0x801 (by decide) rfl rfl)
    (cmp_r32_imm32_rex_effect_exact 0x20976d 0x41 0xf8 0x801 (by decide) rfl rfl)
    h.pc code20976d.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 8).setWidth 32) (0x801)
  exact exactFlags e.flags

theorem op209774 (o : Ordinary r) (h : Reached r k root 0x209774) (b : Bool)
    (flag : cc (stage r k) 3 = b) : Keep r k root (if b then 0x2097fd else 0x20977a) :=
  cond32 o h 3 0x83 b flag code209774.slice (by decide)

theorem op20977a (o : Ordinary r) (h : Reached r k root 0x20977a)
    (eq : R r k 5 + 0xffffffffffffffd0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20977e a (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffd0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20977e (R r k 2) wr
    (mov_m64_r64_effect_step_data 0x20977a 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x20977a 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code20977a.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20977e (o : Ordinary r) (h : Reached r k root 0x20977e)
    (eq : R r k 5 + 0xffffffffffffffc8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209782 a (R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209782 (R r k 7) wr
    (mov_m64_r64_effect_step_data 0x20977e 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x20977e 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code20977e.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209782 (o : Ordinary r) (h : Reached r k root 0x209782)
    (eq : R r k 5 + 0xffffffffffffffc0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209786 a (R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209786 (R r k 6) wr
    (mov_m64_r64_effect_step_data 0x209782 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209782 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209782.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209786 (o : Ordinary r) (h : Reached r k root 0x209786) :
    Put r k root 0x209789 0 (((R r k 0).setWidth 32 <<< 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209789
    (shl_r32_imm8_effect_step 0x209786 0xe0 0x4 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209786 0xe0 0x4 rfl rfl)
    h.pc code209786.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209789 (o : Ordinary r) (h : Reached r k root 0x209789)
    {v : BitVec 32} (eq : R r k 13 + (R r k 0 <<< 0) + 0x0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x20978e 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 13 + (R r k 0 <<< 0) + 0x0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 13 + (R r k 0 <<< 0) + 0x0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20978e
    (mov_r32_m32_effect_step_data 0x209789 0x41 (by decide) 0 (.sib 13 (some 0) 0 (.d8 0x0)) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x209789 0x41 (by decide) 0 (.sib 13 (some 0) 0 (.d8 0x0)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209789.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20978e (o : Ordinary r) (h : Reached r k root 0x20978e) :
    Put r k root 0x209790 0 ((~~~(R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209790
    (not_r32_effect_step 0x20978e 0xd0 rfl rfl)
    (not_r32_effect_exact 0x20978e 0xd0 rfl rfl)
    h.pc code20978e.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209790 (o : Ordinary r) (h : Reached r k root 0x209790) :
    Put r k root 0x209793 15 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209793
    (xor_r32_r32_rex_effect_step 0x209790 0x45 0xff (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x209790 0x45 0xff (by decide) rfl)
    h.pc code209790.slice rfl rfl
  · refine put step o (by have z : reg t 15 = ((R r k 15).setWidth 32 ^^^ (R r k 15).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem op209793 (o : Ordinary r) (h : Reached r k root 0x209793) :
    Keep r k root 0x209798 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 0).setWidth 32 &&& 0xc000000 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209798
    (test_eax_imm32_effect_step 0x209793 0xc000000)
    (test_eax_imm32_effect_exact 0x209793 0xc000000)
    h.pc code209793.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 0).setWidth 32 &&& 0xc000000) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209798 (o : Ordinary r) (h : Reached r k root 0x209798) :
    Put r k root 0x20979c 15 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 15)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20979c
    (setcc_r8_rex_effect_step 0x209798 4 0x41 (by decide) 0xc7 rfl (cc (stage r k) 4))
    (setcc_r8_rex_effect_exact 0x209798 4 0x41 (by decide) 0xc7 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code209798.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op20979c (o : Ordinary r) (h : Reached r k root 0x20979c) :
    Put r k root 0x20979f 0 (((R r k 14).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20979f
    (mov_r32_r32_rex_effect_step 0x20979c 0x44 0xf0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x20979c 0x44 0xf0 (by decide) rfl)
    h.pc code20979c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20979f (o : Ordinary r) (h : Reached r k root 0x20979f) :
    Put r k root 0x2097a2 0 (((R r k 0).setWidth 32 <<< 0xb).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097a2
    (shl_r32_imm8_effect_step 0x20979f 0xe0 0xb rfl rfl)
    (shl_r32_imm8_effect_exact 0x20979f 0xe0 0xb rfl rfl)
    h.pc code20979f.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2097a2 (o : Ordinary r) (h : Reached r k root 0x2097a2) :
    Put r k root 0x2097a6 12 (R r k 0 + (R r k 1 <<< 0) + 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097a6
    (lea_r64_effect_step 0x2097a2 0x4c (by decide) 4 (.sib 0 (some 1) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x2097a2 0x4c (by decide) 4 (.sib 0 (some 1) 0 .none) (by decide) rfl rfl)
    h.pc code2097a2.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem op2097a6 (o : Ordinary r) (h : Reached r k root 0x2097a6) :
    Put r k root 0x2097ad 12 (R r k 12 + 0x1610000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097ad
    (add_r64_imm32_effect_step 0x2097a6 0x49 0xc4 0x1610000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x2097a6 0x49 0xc4 0x1610000 (by decide) rfl rfl)
    h.pc code2097a6.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem op2097ad (o : Ordinary r) (h : Reached r k root 0x2097ad) :
    Put r k root 0x2097b2 7 (0x62a9c0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097b2
    (mov_r32_imm32_effect_step 0x2097ad 0xbf (by unfold MovImmOpcode; decide) 0x62a9c0)
    (mov_r32_imm32_effect_exact 0x2097ad 0xbf (by unfold MovImmOpcode; decide) 0x62a9c0)
    h.pc code2097ad.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op2097b2 (o : Ordinary r) (h : Reached r k root 0x2097b2) :
    Put r k root 0x2097b5 6 (R r k 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097b5
    (mov_r64_r64_effect_step 0x2097b2 0x4c 0xe6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2097b2 0x4c 0xe6 (by decide) rfl)
    h.pc code2097b2.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op2097b5 (o : Ordinary r) (h : Reached r k root 0x2097b5) :
    Put r k root 0x2097b8 2 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097b8
    (mov_r64_r64_effect_step 0x2097b5 0x48 0xda (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2097b5 0x48 0xda (by decide) rfl)
    h.pc code2097b5.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op2097b8 (o : Ordinary r) (h : Reached r k root 0x2097b8)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x207560 a 0x2097bd ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffdda3 code2097b8.slice (by decide)

theorem op2097bd (o : Ordinary r) (h : Reached r k root 0x2097bd) :
    Put r k root 0x2097c0 15 (((R r k 15).setWidth 32 &&& (R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097c0
    (and_r32_r32_rex_effect_step 0x2097bd 0x41 0xc7 (by decide) rfl)
    (and_r32_r32_rex_effect_exact 0x2097bd 0x41 0xc7 (by decide) rfl)
    h.pc code2097bd.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem op2097c0 (o : Ordinary r) (h : Reached r k root 0x2097c0) :
    Keep r k root 0x2097c3 ∧
    cc (stage r (k+1)) 4 = decide (R r k 15 &&& R r k 15 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097c3
    (test_r64_r64_effect_step 0x2097c0 0x4d 0xff (by decide) rfl)
    (test_r64_r64_effect_exact 0x2097c0 0x4d 0xff (by decide) rfl)
    h.pc code2097c0.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((R r k 15 &&& R r k 15) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op2097c3 (o : Ordinary r) (h : Reached r k root 0x2097c3) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209810 else 0x2097c5) :=
  cond8 o h 4 0x4b b flag code2097c3.slice (by decide)

theorem op2097c5 (o : Ordinary r) (h : Reached r k root 0x2097c5)
    {v : BitVec 64} (eq : R r k 5 + 0xffffffffffffffd0 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x2097c9 0 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 5 + 0xffffffffffffffd0) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 5 + 0xffffffffffffffd0) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2097c9
    (mov_r64_m64_effect_step_data 0x2097c5 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2097c5 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2097c5.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2097c9 (o : Ordinary r) (h : Reached r k root 0x2097c9) :
    Keep r k root 0x2097cc ∧
    flags (stage r (k+1)) = cmpSpec (R r k 3) (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097cc
    (cmp_r64_r64_effect_step 0x2097c9 0x48 0xc3 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x2097c9 0x48 0xc3 (by decide) rfl)
    h.pc code2097c9.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 3) (R r k 0)
  exact exactFlags e.flags

theorem op2097cc (o : Ordinary r) (h : Reached r k root 0x2097cc) :
    Put r k root 0x2097cf 3 ((if cc (stage r k) 7 then (R r k 0).setWidth 32 else (R r k 3).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097cf
    (cmov_r32_r32_effect_step 0x2097cc 7 0xd8 rfl (cc (stage r k) 7))
    (cmov_r32_r32_effect_exact 0x2097cc 7 0xd8 rfl (cc (stage r k) 7))
    ⟨h.pc,rfl⟩ code2097cc.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op2097cf (o : Ordinary r) (h : Reached r k root 0x2097cf) :
    Put r k root 0x2097d2 3 (((R r k 3).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097d2
    (movzx_r32_r16_effect_step 0x2097cf 0xdb rfl)
    (movzx_r32_r16_effect_exact 0x2097cf 0xdb rfl)
    h.pc code2097cf.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op2097d2 (o : Ordinary r) (h : Reached r k root 0x2097d2)
    {v : BitVec 64} (eq : R r k 5 + 0xffffffffffffffc8 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x2097d6 7 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 5 + 0xffffffffffffffc8) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 5 + 0xffffffffffffffc8) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2097d6
    (mov_r64_m64_effect_step_data 0x2097d2 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2097d2 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2097d2.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op2097d6 (o : Ordinary r) (h : Reached r k root 0x2097d6)
    {v : BitVec 64} (eq : R r k 5 + 0xffffffffffffffc0 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x2097da 6 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 5 + 0xffffffffffffffc0) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 5 + 0xffffffffffffffc0) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2097da
    (mov_r64_m64_effect_step_data 0x2097d6 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2097d6 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2097d6.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op2097da (o : Ordinary r) (h : Reached r k root 0x2097da) :
    Put r k root 0x2097dd 2 (R r k 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097dd
    (mov_r64_r64_effect_step 0x2097da 0x4c 0xe2 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2097da 0x4c 0xe2 (by decide) rfl)
    h.pc code2097da.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op2097dd (o : Ordinary r) (h : Reached r k root 0x2097dd) :
    Put r k root 0x2097e0 1 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097e0
    (mov_r64_r64_effect_step 0x2097dd 0x48 0xd9 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2097dd 0x48 0xd9 (by decide) rfl)
    h.pc code2097dd.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2097e0 (o : Ordinary r) (h : Reached r k root 0x2097e0)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x205b90 a 0x2097e5 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffc3ab code2097e0.slice (by decide)

theorem op2097e5 (o : Ordinary r) (h : Reached r k root 0x2097e5) :
    Keep r k root 0x2097e8 ∧
    cc (stage r (k+1)) 4 = decide (R r k 0 &&& R r k 0 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097e8
    (test_r64_r64_effect_step 0x2097e5 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x2097e5 0x48 0xc0 (by decide) rfl)
    h.pc code2097e5.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((R r k 0 &&& R r k 0) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op2097e8 (o : Ordinary r) (h : Reached r k root 0x2097e8) :
    Put r k root 0x2097ef 0 (0xfffffffffffffff2) ∧
    ∀ j, cc (stage r (k+1)) j = cc (stage r k) j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097ef
    (mov_r64_imm32_effect_step 0x2097e8 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x2097e8 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc code2097e8.slice rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  intro j
  change cc t j = _
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2097ef (o : Ordinary r) (h : Reached r k root 0x2097ef) :
    Put r k root 0x2097f3 0 (if cc (stage r k) 4 then R r k 3 else R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097f3
    (cmov_r64_r64_effect_step 0x2097ef 4 0x48 (by decide) 0xc3 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x2097ef 4 0x48 (by decide) 0xc3 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code2097ef.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2097f3 (o : Ordinary r) (h : Reached r k root 0x2097f3) :
    Keep r k root 0x209817 :=
  jump8 o h 0x22 code2097f3.slice (by decide)

theorem op2097f5 (o : Ordinary r) (h : Reached r k root 0x2097f5) :
    Put r k root 0x2097fc 0 (0xffffffffffffffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2097fc
    (mov_r64_imm32_effect_step 0x2097f5 0x48 0xc0 (by decide) rfl rfl 0xffffffff)
    (mov_r64_imm32_effect_exact 0x2097f5 0x48 0xc0 (by decide) rfl rfl 0xffffffff)
    h.pc code2097f5.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2097fc (o : Ordinary r) (h : Reached r k root 0x2097fc)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code2097fc.slice

theorem op2097fd (o : Ordinary r) (h : Reached r k root 0x2097fd)
    (eq : 0x62a9d8 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209807 a (0x0#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (0x62a9d8) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209807 (0x0#32) wr
    (mov_m32_imm32_effect_step_data 0x2097fd (.rip 0x4211d1) (by decide) rfl rfl 0x0)
    (mov_m32_imm32_effect_exact_data 0x2097fd (.rip 0x4211d1) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code2097fd.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209807 (o : Ordinary r) (h : Reached r k root 0x209807) :
    Put r k root 0x20980e 0 (0xfffffffffffffffb) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20980e
    (mov_r64_imm32_effect_step 0x209807 0x48 0xc0 (by decide) rfl rfl 0xfffffffb)
    (mov_r64_imm32_effect_exact 0x209807 0x48 0xc0 (by decide) rfl rfl 0xfffffffb)
    h.pc code209807.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20980e (o : Ordinary r) (h : Reached r k root 0x20980e) :
    Keep r k root 0x20988f :=
  jump8 o h 0x7f code20980e.slice (by decide)

theorem op209810 (o : Ordinary r) (h : Reached r k root 0x209810) :
    Put r k root 0x209817 0 (0xfffffffffffffff5) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209817
    (mov_r64_imm32_effect_step 0x209810 0x48 0xc0 (by decide) rfl rfl 0xfffffff5)
    (mov_r64_imm32_effect_exact 0x209810 0x48 0xc0 (by decide) rfl rfl 0xfffffff5)
    h.pc code209810.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low.NicSys
