import Harness.Proofs.NicSysBar
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicDone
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
open NicSys

theorem op209420 (o : Ordinary r) (h : Reached r k root 0x209420)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209421 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code209420.slice

theorem op209421 (o : Ordinary r) (h : Reached r k root 0x209421) :
    Put r k root 0x209424 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209424
    (mov_r64_r64_effect_step 0x209421 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209421 0x48 0xe5 (by decide) rfl)
    h.pc code209421.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op209424 (o : Ordinary r) (h : Reached r k root 0x209424)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209425 a (R r k 3) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x53 (by unfold PushOpcode; decide) code209424.slice

theorem op209425 (o : Ordinary r) (h : Reached r k root 0x209425)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209426 a (R r k 0) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x50 (by unfold PushOpcode; decide) code209425.slice

theorem op209426 (o : Ordinary r) (h : Reached r k root 0x209426)
    (eq : 0x62a9d8 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209430 a (0x0#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (0x62a9d8) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209430 (0x0#32) wr
    (mov_m32_imm32_effect_step_data 0x209426 (.rip 0x4215a8) (by decide) rfl rfl 0x0)
    (mov_m32_imm32_effect_exact_data 0x209426 (.rip 0x4215a8) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code209426.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209430 (o : Ordinary r) (h : Reached r k root 0x209430) :
    Keep r k root 0x209432 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 7).setWidth 32 &&& (R r k 7).setWidth 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209432
    (test_r32_r32_effect_step 0x209430 0xff rfl)
    (test_r32_r32_effect_exact 0x209430 0xff rfl)
    h.pc code209430.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 7).setWidth 32 &&& (R r k 7).setWidth 32) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209432 (o : Ordinary r) (h : Reached r k root 0x209432) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209449 else 0x209434) :=
  cond8 o h 4 0x15 b flag code209432.slice (by decide)

theorem op209434 (o : Ordinary r) (h : Reached r k root 0x209434)
    {v : BitVec 16} (eq : 0x62a9e0 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Keep r k root 0x20943c ∧
    flags (stage r (k+1)) = cmpSpec (v) (0xb) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e0) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e0) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20943c
    (cmp_m16_imm8_effect_step_data 0x209434 (.rip 0x4215a4) (by decide) rfl rfl 0xb)
    (cmp_m16_imm8_effect_exact_data 0x209434 (.rip 0x4215a4) (by decide) rfl rfl 0xb)
    ⟨h.pc,rd.limit,rd⟩ code209434.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0xb)
  rw [←read]
  exact exactFlags e.flags

theorem op20943c (o : Ordinary r) (h : Reached r k root 0x20943c) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x20947b else 0x20943e) :=
  cond8 o h 5 0x3d b flag code20943c.slice (by decide)

theorem op20943e (o : Ordinary r) (h : Reached r k root 0x20943e) :
    Put r k root 0x209442 4 (R r k 4 + 0x8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209442
    (add_r64_imm8_effect_step 0x20943e 0x48 0xc4 0x8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x20943e 0x48 0xc4 0x8 (by decide) rfl rfl)
    h.pc code20943e.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op209442 (o : Ordinary r) (h : Reached r k root 0x209442)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209443 sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code209442.slice

theorem op209443 (o : Ordinary r) (h : Reached r k root 0x209443)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209444 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code209443.slice

theorem op209444 (o : Ordinary r) (h : Reached r k root 0x209444) :
    Keep r k root 0x20a050 :=
  jump32 o h 0xc07 code209444.slice (by decide)

theorem op20947b (o : Ordinary r) (h : Reached r k root 0x20947b) :
    Put r k root 0x20947f 4 (R r k 4 + 0x8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20947f
    (add_r64_imm8_effect_step 0x20947b 0x48 0xc4 0x8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x20947b 0x48 0xc4 0x8 (by decide) rfl rfl)
    h.pc code20947b.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op20947f (o : Ordinary r) (h : Reached r k root 0x20947f)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209480 sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code20947f.slice

theorem op209480 (o : Ordinary r) (h : Reached r k root 0x209480)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209481 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code209480.slice

theorem op209481 (o : Ordinary r) (h : Reached r k root 0x209481)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code209481.slice

theorem op2095e0 (o : Ordinary r) (h : Reached r k root 0x2095e0)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095e1 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code2095e0.slice

theorem op2095e1 (o : Ordinary r) (h : Reached r k root 0x2095e1) :
    Put r k root 0x2095e4 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095e4
    (mov_r64_r64_effect_step 0x2095e1 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2095e1 0x48 0xe5 (by decide) rfl)
    h.pc code2095e1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op2095e4 (o : Ordinary r) (h : Reached r k root 0x2095e4)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095e6 a (R r k 15) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x57 (by unfold PushOpcode; decide) code2095e4.slice

theorem op2095e6 (o : Ordinary r) (h : Reached r k root 0x2095e6)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095e8 a (R r k 14) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x56 (by unfold PushOpcode; decide) code2095e6.slice

theorem op2095e8 (o : Ordinary r) (h : Reached r k root 0x2095e8)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095ea a (R r k 13) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x55 (by unfold PushOpcode; decide) code2095e8.slice

theorem op2095ea (o : Ordinary r) (h : Reached r k root 0x2095ea)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095ec a (R r k 12) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x54 (by unfold PushOpcode; decide) code2095ea.slice

theorem op2095ec (o : Ordinary r) (h : Reached r k root 0x2095ec)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095ed a (R r k 3) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x53 (by unfold PushOpcode; decide) code2095ec.slice

theorem op2095ed (o : Ordinary r) (h : Reached r k root 0x2095ed)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2095ee a (R r k 0) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x50 (by unfold PushOpcode; decide) code2095ed.slice

theorem op2095ee (o : Ordinary r) (h : Reached r k root 0x2095ee) :
    Put r k root 0x2095f1 3 (R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095f1
    (mov_r64_r64_effect_step 0x2095ee 0x48 0xfb (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2095ee 0x48 0xfb (by decide) rfl)
    h.pc code2095ee.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op2095f1 (o : Ordinary r) (h : Reached r k root 0x2095f1) :
    Put r k root 0x2095f7 15 (0x1603000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2095f7
    (mov_r32_imm32_rex_effect_step 0x2095f1 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x1603000)
    (mov_r32_imm32_rex_effect_exact 0x2095f1 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x1603000)
    h.pc code2095f1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op2095f7 (o : Ordinary r) (h : Reached r k root 0x2095f7)
    {v : BitVec 8} (eq : 0x62a9e4 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x2095ff 12 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e4) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e4) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2095ff
    (movzx_r32_m8_rex_effect_step_data 0x2095f7 0x44 (by decide) 4 (.rip 0x4213e5) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x2095f7 0x44 (by decide) 4 (.rip 0x4213e5) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2095f7.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem op2095ff (o : Ordinary r) (h : Reached r k root 0x2095ff) :
    Put r k root 0x209605 13 (0xf423f) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209605
    (mov_r32_imm32_rex_effect_step 0x2095ff 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0xf423f)
    (mov_r32_imm32_rex_effect_exact 0x2095ff 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0xf423f)
    h.pc code2095ff.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op209605 (o : Ordinary r) (h : Reached r k root 0x209605)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x206d60 a 0x20960a ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffd756 code209605.slice (by decide)

theorem op20960a (o : Ordinary r) (h : Reached r k root 0x20960a) :
    Put r k root 0x20960d 14 (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20960d
    (mov_r64_r64_effect_step 0x20960a 0x49 0xc6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20960a 0x49 0xc6 (by decide) rfl)
    h.pc code20960a.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op20960d (o : Ordinary r) (h : Reached r k root 0x20960d) :
    Keep r k root 0x209610 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209610
    (nop_m_effect_step 0x20960d [] (by decide) (by decide) (.base 0 .none) (by decide) rfl rfl)
    (nop_m_effect_exact 0x20960d [] (by decide) (by decide) (.base 0 .none) (by decide) rfl rfl)
    h.pc code20960d.slice rfl rfl
  exact keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

theorem op209610 (o : Ordinary r) (h : Reached r k root 0x209610)
    {v : BitVec 8} (eq : R r k 15 + (R r k 12 <<< 3) + 0x3 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x209616 ∧
    cc (stage r (k+1)) 4 = decide (v &&& 0x1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 15 + (R r k 12 <<< 3) + 0x3) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 15 + (R r k 12 <<< 3) + 0x3) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209616
    (test_m8_imm8_rex_effect_step_data 0x209610 0x43 (by decide) (.sib 15 (some 12) 3 (.d8 0x3)) (by decide) rfl rfl 0x1)
    (test_m8_imm8_rex_effect_exact_data 0x209610 0x43 (by decide) (.sib 15 (some 12) 3 (.d8 0x3)) (by decide) rfl rfl 0x1)
    ⟨h.pc,rd.limit,rd⟩ code209610.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((memLoad (stage r k).external (R r k 15 + (R r k 12 <<< 3) + 0x3) 8 &&& 0x1) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,read,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209616 (o : Ordinary r) (h : Reached r k root 0x209616) :
    Put r k root 0x209619 0 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209619
    (setcc_r8_effect_step 0x209616 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x209616 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code209616.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209619 (o : Ordinary r) (h : Reached r k root 0x209619)
    {v : BitVec 8} (eq : 0x62a9e5 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x209620 ∧
    cc (stage r (k+1)) 4 = decide (v &&& 0x1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e5) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e5) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209620
    (test_m8_imm8_effect_step_data 0x209619 (.rip 0x4213c5) (by decide) rfl rfl 0x1)
    (test_m8_imm8_effect_exact_data 0x209619 (.rip 0x4213c5) (by decide) rfl rfl 0x1)
    ⟨h.pc,rd.limit,rd⟩ code209619.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = ((memLoad (stage r k).external (0x62a9e5) 8 &&& 0x1) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,read,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209620 (o : Ordinary r) (h : Reached r k root 0x209620) :
    Put r k root 0x209623 1 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209623
    (setcc_r8_effect_step 0x209620 4 0xc1 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x209620 4 0xc1 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code209620.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209623 (o : Ordinary r) (h : Reached r k root 0x209623) :
    Keep r k root 0x209625 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 0).setWidth 8) ((R r k 1).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209625
    (cmp_r8_r8_effect_step 0x209623 0xc8 rfl (by decide) (by decide))
    (cmp_r8_r8_effect_exact 0x209623 0xc8 rfl (by decide) (by decide))
    h.pc code209623.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 0).setWidth 8) ((R r k 1).setWidth 8)
  exact exactFlags e.flags

theorem op209625 (o : Ordinary r) (h : Reached r k root 0x209625) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x209644 else 0x209627) :=
  cond8 o h 5 0x1d b flag code209625.slice (by decide)

theorem op209627 (o : Ordinary r) (h : Reached r k root 0x209627)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x206d60 a 0x20962c ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffd734 code209627.slice (by decide)

theorem op20962c (o : Ordinary r) (h : Reached r k root 0x20962c) :
    Put r k root 0x20962f 0 (R r k 0 - R r k 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20962f
    (sub_r64_r64_effect_step 0x20962c 0x4c 0xf0 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x20962c 0x4c 0xf0 (by decide) rfl)
    h.pc code20962c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20962f (o : Ordinary r) (h : Reached r k root 0x20962f) :
    Put r k root 0x209633 13 (((R r k 13).setWidth 32 - 0x1).setWidth 64) ∧
    cc (stage r (k+1)) 2 = decide (((R r k 13).setWidth 32).toNat < 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209633
    (sub_r32_imm8_rex_effect_step 0x20962f 0x41 0xed 0x1 (by decide) rfl rfl)
    (sub_r32_imm8_rex_effect_exact 0x20962f 0x41 0xed 0x1 (by decide) rfl rfl)
    h.pc code20962f.slice rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 2 = _
  rw [cc,condHolds_2]
  exact congrArg StatusFlags.CF (exactFlags e.flags)

theorem op209633 (o : Ordinary r) (h : Reached r k root 0x209633) :
    Put r k root 0x209636 1 (mergeGPR 8 (if cc (stage r k) 2 then 1 else 0) (R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209636
    (setcc_r8_effect_step 0x209633 2 0xc1 rfl (by decide) (cc (stage r k) 2))
    (setcc_r8_effect_exact 0x209633 2 0xc1 rfl (by decide) (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ code209633.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209636 (o : Ordinary r) (h : Reached r k root 0x209636) :
    Keep r k root 0x20963c ∧
    flags (stage r (k+1)) = cmpSpec (R r k 0) (0x98967f) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20963c
    (cmp_rax_imm32_effect_step 0x209636 0x48 0x98967f (by decide))
    (cmp_rax_imm32_effect_exact 0x209636 0x48 0x98967f (by decide))
    h.pc code209636.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 0) (0x98967f)
  exact exactFlags e.flags

theorem op20963c (o : Ordinary r) (h : Reached r k root 0x20963c) (b : Bool)
    (flag : cc (stage r k) 7 = b) : Keep r k root (if b then 0x20965d else 0x20963e) :=
  cond8 o h 7 0x1f b flag code20963c.slice (by decide)

theorem op20963e (o : Ordinary r) (h : Reached r k root 0x20963e) :
    Keep r k root 0x209640 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 1).setWidth 8 &&& (R r k 1).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209640
    (test_r8_r8_effect_step 0x20963e 0xc9 rfl (by decide) (by decide))
    (test_r8_r8_effect_exact 0x20963e 0xc9 rfl (by decide) (by decide))
    h.pc code20963e.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 1).setWidth 8 &&& (R r k 1).setWidth 8) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209640 (o : Ordinary r) (h : Reached r k root 0x209640) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209610 else 0x209642) :=
  cond8 o h 4 0xce b flag code209640.slice (by decide)

theorem op209642 (o : Ordinary r) (h : Reached r k root 0x209642) :
    Keep r k root 0x20965d :=
  jump8 o h 0x19 code209642.slice (by decide)

theorem op209644 (o : Ordinary r) (h : Reached r k root 0x209644)
    {v : BitVec 16} (eq : R r k 15 + (R r k 12 <<< 3) + 0 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Keep r k root 0x20964a ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 15 + (R r k 12 <<< 3) + 0) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 15 + (R r k 12 <<< 3) + 0) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20964a
    (cmp_m16_imm8_rex_effect_step_data 0x209644 0x43 (by decide) (.sib 15 (some 12) 3 .none) (by decide) rfl rfl 0x0)
    (cmp_m16_imm8_rex_effect_exact_data 0x209644 0x43 (by decide) (.sib 15 (some 12) 3 .none) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code209644.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op20964a (o : Ordinary r) (h : Reached r k root 0x20964a) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x20965d else 0x20964c) :=
  cond8 o h 5 0x11 b flag code20964a.slice (by decide)

theorem op20964c (o : Ordinary r) (h : Reached r k root 0x20964c)
    {v : BitVec 8} (eq : R r k 15 + (R r k 12 <<< 3) + 0x2 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x209652 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 15 + (R r k 12 <<< 3) + 0x2) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 15 + (R r k 12 <<< 3) + 0x2) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209652
    (cmp_m8_imm8_rex_effect_step_data 0x20964c 0x43 (by decide) (.sib 15 (some 12) 3 (.d8 0x2)) (by decide) rfl rfl 0x0)
    (cmp_m8_imm8_rex_effect_exact_data 0x20964c 0x43 (by decide) (.sib 15 (some 12) 3 (.d8 0x2)) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code20964c.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op209652 (o : Ordinary r) (h : Reached r k root 0x209652) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x20965d else 0x209654) :=
  cond8 o h 5 0x9 b flag code209652.slice (by decide)

theorem op209654 (o : Ordinary r) (h : Reached r k root 0x209654)
    {v : BitVec 16} (eq : R r k 15 + (R r k 12 <<< 3) + 0x4 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Keep r k root 0x20965b ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 15 + (R r k 12 <<< 3) + 0x4) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 15 + (R r k 12 <<< 3) + 0x4) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x20965b
    (cmp_m16_imm8_rex_effect_step_data 0x209654 0x43 (by decide) (.sib 15 (some 12) 3 (.d8 0x4)) (by decide) rfl rfl 0x0)
    (cmp_m16_imm8_rex_effect_exact_data 0x209654 0x43 (by decide) (.sib 15 (some 12) 3 (.d8 0x4)) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code209654.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op20965b (o : Ordinary r) (h : Reached r k root 0x20965b) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209680 else 0x20965d) :=
  cond8 o h 4 0x23 b flag code20965b.slice (by decide)

theorem op20965d (o : Ordinary r) (h : Reached r k root 0x20965d) :
    Put r k root 0x209662 7 (0x1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209662
    (mov_r32_imm32_effect_step 0x20965d 0xbf (by unfold MovImmOpcode; decide) 0x1)
    (mov_r32_imm32_effect_exact 0x20965d 0xbf (by unfold MovImmOpcode; decide) 0x1)
    h.pc code20965d.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op209662 (o : Ordinary r) (h : Reached r k root 0x209662)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209420 a 0x209667 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xfffffdb9 code209662.slice (by decide)

theorem op209667 (o : Ordinary r) (h : Reached r k root 0x209667) :
    Put r k root 0x20966e 3 (0xfffffffffffffffb) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20966e
    (mov_r64_imm32_effect_step 0x209667 0x48 0xc3 (by decide) rfl rfl 0xfffffffb)
    (mov_r64_imm32_effect_exact 0x209667 0x48 0xc3 (by decide) rfl rfl 0xfffffffb)
    h.pc code209667.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op20966e (o : Ordinary r) (h : Reached r k root 0x20966e) :
    Put r k root 0x209671 0 (R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209671
    (mov_r64_r64_effect_step 0x20966e 0x48 0xd8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20966e 0x48 0xd8 (by decide) rfl)
    h.pc code20966e.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209671 (o : Ordinary r) (h : Reached r k root 0x209671) :
    Put r k root 0x209675 4 (R r k 4 + 0x8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209675
    (add_r64_imm8_effect_step 0x209671 0x48 0xc4 0x8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x209671 0x48 0xc4 0x8 (by decide) rfl rfl)
    h.pc code209671.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op209675 (o : Ordinary r) (h : Reached r k root 0x209675)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209676 sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code209675.slice

theorem op209676 (o : Ordinary r) (h : Reached r k root 0x209676)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209678 sp 12 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5c (by unfold PopOpcode; decide) (by decide) code209676.slice

theorem op209678 (o : Ordinary r) (h : Reached r k root 0x209678)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20967a sp 13 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code209678.slice

theorem op20967a (o : Ordinary r) (h : Reached r k root 0x20967a)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20967c sp 14 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5e (by unfold PopOpcode; decide) (by decide) code20967a.slice

theorem op20967c (o : Ordinary r) (h : Reached r k root 0x20967c)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20967e sp 15 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5f (by unfold PopOpcode; decide) (by decide) code20967c.slice

theorem op20967e (o : Ordinary r) (h : Reached r k root 0x20967e)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20967f sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code20967e.slice

theorem op20967f (o : Ordinary r) (h : Reached r k root 0x20967f)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code20967f.slice

theorem op209680 (o : Ordinary r) (h : Reached r k root 0x209680)
    {v : BitVec 16} (eq : 0x62a9e4 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209687 a (v + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e4) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e4) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  have wr : Writable (stage r k).external.ram (0x62a9e4) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209687 (memLoad (stage r k).external (0x62a9e4) 16 + 1) wr
    (inc_m16_effect_step_data 0x209680 (.rip 0x42135d) (by decide) rfl rfl)
    (inc_m16_effect_exact_data 0x209680 (.rip 0x42135d) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root,rd⟩ code209680.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [read] at st
  rw [←eq] at low ⊢
  exact written o h.covered st low

theorem op209687 (o : Ordinary r) (h : Reached r k root 0x209687) :
    Keep r k root 0x20966e :=
  jump8 o h 0xe5 code209687.slice (by decide)

theorem op20a050 (o : Ordinary r) (h : Reached r k root 0x20a050)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x20a051 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code20a050.slice

theorem op20a051 (o : Ordinary r) (h : Reached r k root 0x20a051) :
    Put r k root 0x20a054 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a054
    (mov_r64_r64_effect_step 0x20a051 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20a051 0x48 0xe5 (by decide) rfl)
    h.pc code20a051.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op20a054 (o : Ordinary r) (h : Reached r k root 0x20a054) :
    Put r k root 0x20a05b 4 (R r k 4 - 0x80) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a05b
    (sub_r64_imm32_effect_step 0x20a054 0x48 0xec 0x80 (by decide) rfl rfl)
    (sub_r64_imm32_effect_exact 0x20a054 0x48 0xec 0x80 (by decide) rfl rfl)
    h.pc code20a054.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op20a05b (o : Ordinary r) (h : Reached r k root 0x20a05b)
    (eq : R r k 5 + 0xffffffffffffffc0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a063 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a063 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a05b 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a05b 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a05b.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a063 (o : Ordinary r) (h : Reached r k root 0x20a063)
    (eq : R r k 5 + 0xfffffffffffffff8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a06b a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xfffffffffffffff8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a06b (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a063 0x48 (by decide) (.base 5 (.d8 0xf8)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a063 0x48 (by decide) (.base 5 (.d8 0xf8)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a063.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a06b (o : Ordinary r) (h : Reached r k root 0x20a06b)
    (eq : R r k 5 + 0xfffffffffffffff0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a073 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xfffffffffffffff0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a073 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a06b 0x48 (by decide) (.base 5 (.d8 0xf0)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a06b 0x48 (by decide) (.base 5 (.d8 0xf0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a06b.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a073 (o : Ordinary r) (h : Reached r k root 0x20a073)
    (eq : R r k 5 + 0xffffffffffffffe8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a07b a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffe8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a07b (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a073 0x48 (by decide) (.base 5 (.d8 0xe8)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a073 0x48 (by decide) (.base 5 (.d8 0xe8)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a073.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a07b (o : Ordinary r) (h : Reached r k root 0x20a07b)
    (eq : R r k 5 + 0xffffffffffffffe0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a083 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffe0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a083 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a07b 0x48 (by decide) (.base 5 (.d8 0xe0)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a07b 0x48 (by decide) (.base 5 (.d8 0xe0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a07b.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a083 (o : Ordinary r) (h : Reached r k root 0x20a083)
    (eq : R r k 5 + 0xffffffffffffffd8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a08b a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffd8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a08b (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a083 0x48 (by decide) (.base 5 (.d8 0xd8)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a083 0x48 (by decide) (.base 5 (.d8 0xd8)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a083.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a08b (o : Ordinary r) (h : Reached r k root 0x20a08b)
    (eq : R r k 5 + 0xffffffffffffffd0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a093 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffd0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a093 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a08b 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a08b 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a08b.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a093 (o : Ordinary r) (h : Reached r k root 0x20a093)
    (eq : R r k 5 + 0xffffffffffffffc8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a09b a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a09b (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a093 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a093 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a093.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a09b (o : Ordinary r) (h : Reached r k root 0x20a09b)
    (eq : R r k 5 + 0xffffffffffffffc2 = a) (wr0 : Writable (M r k) a 1) :
    Written r k root 0x20a09f a (0x2#8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc2) 1 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a09f (0x2#8) wr
    (mov_m8_imm8_effect_step_data 0x20a09b (.base 5 (.d8 0xc2)) (by decide) rfl rfl 0x2)
    (mov_m8_imm8_effect_exact_data 0x20a09b (.base 5 (.d8 0xc2)) (by decide) rfl rfl 0x2)
    ⟨h.pc,wr.valid root⟩ code20a09b.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a09f (o : Ordinary r) (h : Reached r k root 0x20a09f)
    (eq : R r k 5 + 0xffffffffffffffc4 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x20a0a6 a (0x200000#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc4) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0a6 (0x200000#32) wr
    (mov_m32_imm32_effect_step_data 0x20a09f (.base 5 (.d8 0xc4)) (by decide) rfl rfl 0x200000)
    (mov_m32_imm32_effect_exact_data 0x20a09f (.base 5 (.d8 0xc4)) (by decide) rfl rfl 0x200000)
    ⟨h.pc,wr.valid root⟩ code20a09f.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0a6 (o : Ordinary r) (h : Reached r k root 0x20a0a6) :
    Put r k root 0x20a0aa 7 (R r k 5 + 0xffffffffffffffc0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a0aa
    (lea_r64_effect_step 0x20a0a6 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20a0a6 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    h.pc code20a0a6.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op20a0aa (o : Ordinary r) (h : Reached r k root 0x20a0aa) :
    Put r k root 0x20a0ae 6 (R r k 5 + 0xffffffffffffff80) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a0ae
    (lea_r64_effect_step 0x20a0aa 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20a0aa 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) rfl rfl)
    h.pc code20a0aa.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20a0ae (o : Ordinary r) (h : Reached r k root 0x20a0ae) :
    Put r k root 0x20a0b3 2 (0x989680) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a0b3
    (mov_r32_imm32_effect_step 0x20a0ae 0xba (by unfold MovImmOpcode; decide) 0x989680)
    (mov_r32_imm32_effect_exact 0x20a0ae 0xba (by unfold MovImmOpcode; decide) 0x989680)
    h.pc code20a0ae.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20a0b3 (o : Ordinary r) (h : Reached r k root 0x20a0b3) :
    Put r k root 0x20a0b8 1 (0xf4240) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a0b8
    (mov_r32_imm32_effect_step 0x20a0b3 0xb9 (by unfold MovImmOpcode; decide) 0xf4240)
    (mov_r32_imm32_effect_exact 0x20a0b3 0xb9 (by unfold MovImmOpcode; decide) 0xf4240)
    h.pc code20a0b3.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20a0b8 (o : Ordinary r) (h : Reached r k root 0x20a0b8)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d70 a 0x20a0bd ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xfffffcb3 code20a0b8.slice (by decide)

theorem op20a0bd (o : Ordinary r) (h : Reached r k root 0x20a0bd) :
    Keep r k root 0x20a0bf ∧
    cc (stage r (k+1)) 4 = decide ((R r k 0).setWidth 32 &&& (R r k 0).setWidth 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a0bf
    (test_r32_r32_effect_step 0x20a0bd 0xc0 rfl)
    (test_r32_r32_effect_exact 0x20a0bd 0xc0 rfl)
    h.pc code20a0bd.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 0).setWidth 32 &&& (R r k 0).setWidth 32) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20a0bf (o : Ordinary r) (h : Reached r k root 0x20a0bf) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x20a122 else 0x20a0c1) :=
  cond8 o h 4 0x61 b flag code20a0bf.slice (by decide)

theorem op20a0c1 (o : Ordinary r) (h : Reached r k root 0x20a0c1)
    (eq : R r k 5 + 0xfffffffffffffff8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0c9 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xfffffffffffffff8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0c9 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0c1 0x48 (by decide) (.base 5 (.d8 0xf8)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0c1 0x48 (by decide) (.base 5 (.d8 0xf8)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0c1.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0c9 (o : Ordinary r) (h : Reached r k root 0x20a0c9)
    (eq : R r k 5 + 0xfffffffffffffff3 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0d1 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xfffffffffffffff3) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0d1 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0c9 0x48 (by decide) (.base 5 (.d8 0xf3)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0c9 0x48 (by decide) (.base 5 (.d8 0xf3)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0c9.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0d1 (o : Ordinary r) (h : Reached r k root 0x20a0d1)
    (eq : R r k 5 + 0xffffffffffffffeb = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0d9 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffeb) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0d9 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0d1 0x48 (by decide) (.base 5 (.d8 0xeb)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0d1 0x48 (by decide) (.base 5 (.d8 0xeb)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0d1.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0d9 (o : Ordinary r) (h : Reached r k root 0x20a0d9)
    (eq : R r k 5 + 0xffffffffffffffe3 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0e1 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffe3) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0e1 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0d9 0x48 (by decide) (.base 5 (.d8 0xe3)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0d9 0x48 (by decide) (.base 5 (.d8 0xe3)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0d9.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0e1 (o : Ordinary r) (h : Reached r k root 0x20a0e1)
    (eq : R r k 5 + 0xffffffffffffffdb = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0e9 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffdb) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0e9 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0e1 0x48 (by decide) (.base 5 (.d8 0xdb)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0e1 0x48 (by decide) (.base 5 (.d8 0xdb)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0e1.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0e9 (o : Ordinary r) (h : Reached r k root 0x20a0e9)
    (eq : R r k 5 + 0xffffffffffffffd3 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0f1 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffd3) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0f1 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0e9 0x48 (by decide) (.base 5 (.d8 0xd3)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0e9 0x48 (by decide) (.base 5 (.d8 0xd3)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0e9.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0f1 (o : Ordinary r) (h : Reached r k root 0x20a0f1)
    (eq : R r k 5 + 0xffffffffffffffcb = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a0f9 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffcb) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a0f9 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0f1 0x48 (by decide) (.base 5 (.d8 0xcb)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0f1 0x48 (by decide) (.base 5 (.d8 0xcb)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0f1.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a0f9 (o : Ordinary r) (h : Reached r k root 0x20a0f9)
    (eq : R r k 5 + 0xffffffffffffffc3 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x20a101 a (0x0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc3) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a101 (0x0#64) wr
    (mov_m64_imm32_effect_step_data 0x20a0f9 0x48 (by decide) (.base 5 (.d8 0xc3)) (by decide) rfl rfl 0x0)
    (mov_m64_imm32_effect_exact_data 0x20a0f9 0x48 (by decide) (.base 5 (.d8 0xc3)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a0f9.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a101 (o : Ordinary r) (h : Reached r k root 0x20a101)
    (eq : R r k 5 + 0xffffffffffffffc0 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x20a107 a (0x0#16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc0) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a107 (0x0#16) wr
    (mov_m16_imm16_effect_step_data 0x20a101 (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0x0)
    (mov_m16_imm16_effect_exact_data 0x20a101 (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code20a101.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a107 (o : Ordinary r) (h : Reached r k root 0x20a107)
    (eq : R r k 5 + 0xffffffffffffffc2 = a) (wr0 : Writable (M r k) a 1) :
    Written r k root 0x20a10b a (0x4#8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc2) 1 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20a10b (0x4#8) wr
    (mov_m8_imm8_effect_step_data 0x20a107 (.base 5 (.d8 0xc2)) (by decide) rfl rfl 0x4)
    (mov_m8_imm8_effect_exact_data 0x20a107 (.base 5 (.d8 0xc2)) (by decide) rfl rfl 0x4)
    ⟨h.pc,wr.valid root⟩ code20a107.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20a10b (o : Ordinary r) (h : Reached r k root 0x20a10b) :
    Put r k root 0x20a10f 7 (R r k 5 + 0xffffffffffffffc0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a10f
    (lea_r64_effect_step 0x20a10b 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20a10b 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
    h.pc code20a10b.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op20a10f (o : Ordinary r) (h : Reached r k root 0x20a10f) :
    Put r k root 0x20a113 6 (R r k 5 + 0xffffffffffffff80) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a113
    (lea_r64_effect_step 0x20a10f 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20a10f 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) rfl rfl)
    h.pc code20a10f.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20a113 (o : Ordinary r) (h : Reached r k root 0x20a113) :
    Put r k root 0x20a118 2 (0x989680) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a118
    (mov_r32_imm32_effect_step 0x20a113 0xba (by unfold MovImmOpcode; decide) 0x989680)
    (mov_r32_imm32_effect_exact 0x20a113 0xba (by unfold MovImmOpcode; decide) 0x989680)
    h.pc code20a113.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20a118 (o : Ordinary r) (h : Reached r k root 0x20a118) :
    Put r k root 0x20a11d 1 (0xf4240) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a11d
    (mov_r32_imm32_effect_step 0x20a118 0xb9 (by unfold MovImmOpcode; decide) 0xf4240)
    (mov_r32_imm32_effect_exact 0x20a118 0xb9 (by unfold MovImmOpcode; decide) 0xf4240)
    h.pc code20a118.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20a11d (o : Ordinary r) (h : Reached r k root 0x20a11d)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d70 a 0x20a122 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xfffffc4e code20a11d.slice (by decide)

theorem op20a122 (o : Ordinary r) (h : Reached r k root 0x20a122) :
    Put r k root 0x20a129 4 (R r k 4 + 0x80) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20a129
    (add_r64_imm32_effect_step 0x20a122 0x48 0xc4 0x80 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x20a122 0x48 0xc4 0x80 (by decide) rfl rfl)
    h.pc code20a122.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op20a129 (o : Ordinary r) (h : Reached r k root 0x20a129)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20a12a sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code20a129.slice

theorem op20a12a (o : Ordinary r) (h : Reached r k root 0x20a12a)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code20a12a.slice

end JobChannel.HTTPS.Agent.Low.NicDone
