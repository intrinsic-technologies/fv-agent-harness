import Harness.Proofs.NicSysBar
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.AccImm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Or.Generated.AccImm32.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicAdmin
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

theorem op209d70 (o : Ordinary r) (h : Reached r k root 0x209d70)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d71 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code209d70.slice

theorem op209d71 (o : Ordinary r) (h : Reached r k root 0x209d71) :
    Put r k root 0x209d74 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d74
    (mov_r64_r64_effect_step 0x209d71 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209d71 0x48 0xe5 (by decide) rfl)
    h.pc code209d71.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op209d74 (o : Ordinary r) (h : Reached r k root 0x209d74)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d76 a (R r k 15) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x57 (by unfold PushOpcode; decide) code209d74.slice

theorem op209d76 (o : Ordinary r) (h : Reached r k root 0x209d76)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d78 a (R r k 14) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x56 (by unfold PushOpcode; decide) code209d76.slice

theorem op209d78 (o : Ordinary r) (h : Reached r k root 0x209d78)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d7a a (R r k 13) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x55 (by unfold PushOpcode; decide) code209d78.slice

theorem op209d7a (o : Ordinary r) (h : Reached r k root 0x209d7a)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d7c a (R r k 12) ∧ Trace r k (k+1) (octets a) :=
  NicSys.pushHi o h pos room 0x54 (by unfold PushOpcode; decide) code209d7a.slice

theorem op209d7c (o : Ordinary r) (h : Reached r k root 0x209d7c)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x209d7d a (R r k 3) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x53 (by unfold PushOpcode; decide) code209d7c.slice

theorem op209d7d (o : Ordinary r) (h : Reached r k root 0x209d7d) :
    Put r k root 0x209d81 4 (R r k 4 - 0x18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d81
    (sub_r64_imm8_effect_step 0x209d7d 0x48 0xec 0x18 (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact 0x209d7d 0x48 0xec 0x18 (by decide) rfl rfl)
    h.pc code209d7d.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op209d81 (o : Ordinary r) (h : Reached r k root 0x209d81) :
    Put r k root 0x209d84 14 (((R r k 1).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d84
    (mov_r32_r32_rex_effect_step 0x209d81 0x41 0xce (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x209d81 0x41 0xce (by decide) rfl)
    h.pc code209d81.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op209d84 (o : Ordinary r) (h : Reached r k root 0x209d84) :
    Put r k root 0x209d87 15 (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d87
    (mov_r64_r64_effect_step 0x209d84 0x49 0xd7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209d84 0x49 0xd7 (by decide) rfl)
    h.pc code209d84.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op209d87 (o : Ordinary r) (h : Reached r k root 0x209d87) :
    Put r k root 0x209d8a 12 (R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d8a
    (mov_r64_r64_effect_step 0x209d87 0x49 0xf4 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209d87 0x49 0xf4 (by decide) rfl)
    h.pc code209d87.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem op209d8a (o : Ordinary r) (h : Reached r k root 0x209d8a) :
    Put r k root 0x209d8f 6 (0x1601000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d8f
    (mov_r32_imm32_effect_step 0x209d8a 0xbe (by unfold MovImmOpcode; decide) 0x1601000)
    (mov_r32_imm32_effect_exact 0x209d8a 0xbe (by unfold MovImmOpcode; decide) 0x1601000)
    h.pc code209d8a.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op209d8f (o : Ordinary r) (h : Reached r k root 0x209d8f)
    {v : BitVec 16} (eq : 0x62a9e0 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x209d96 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e0) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e0) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209d96
    (movzx_r32_m16_effect_step_data 0x209d8f 0 (.rip 0x420c4a) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x209d8f 0 (.rip 0x420c4a) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209d8f.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209d96 (o : Ordinary r) (h : Reached r k root 0x209d96) :
    Put r k root 0x209d99 13 (((R r k 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d99
    (mov_r32_r32_rex_effect_step 0x209d96 0x41 0xc5 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x209d96 0x41 0xc5 (by decide) rfl)
    h.pc code209d96.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op209d99 (o : Ordinary r) (h : Reached r k root 0x209d99) :
    Put r k root 0x209d9d 13 (((R r k 13).setWidth 32 &&& 0x1f).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d9d
    (and_r32_imm8_rex_effect_step 0x209d99 0x41 0xe5 0x1f (by decide) rfl rfl)
    (and_r32_imm8_rex_effect_exact 0x209d99 0x41 0xe5 0x1f (by decide) rfl rfl)
    h.pc code209d99.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem op209d9d (o : Ordinary r) (h : Reached r k root 0x209d9d) :
    Put r k root 0x209d9f 3 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209d9f
    (xor_r32_r32_effect_step 0x209d9d 0xdb rfl)
    (xor_r32_r32_effect_exact 0x209d9d 0xdb rfl)
    h.pc code209d9d.slice rfl rfl
  · refine put step o (by have z : reg t 3 = ((R r k 3).setWidth 32 ^^^ (R r k 3).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem op209d9f (o : Ordinary r) (h : Reached r k root 0x209d9f) :
    Keep r k root 0x209da1 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 0).setWidth 8 &&& 0x20 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209da1
    (test_al_imm8_effect_step 0x209d9f 0x20)
    (test_al_imm8_effect_exact 0x209d9f 0x20)
    h.pc code209d9f.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 0).setWidth 8 &&& 0x20) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209da1 (o : Ordinary r) (h : Reached r k root 0x209da1) :
    Put r k root 0x209da4 3 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 3)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209da4
    (setcc_r8_effect_step 0x209da1 4 0xc3 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x209da1 4 0xc3 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code209da1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op209da4 (o : Ordinary r) (h : Reached r k root 0x209da4)
    (eq : R r k 7 + 0 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209da8 a ((R r k 13).setWidth 16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 7 + 0) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209da8 ((R r k 13).setWidth 16) wr
    (mov_m16_r16_rex_effect_step_data 0x209da4 0x44 (by decide) 5 (.base 7 .none) (by decide) rfl rfl)
    (mov_m16_r16_rex_effect_exact_data 0x209da4 0x44 (by decide) 5 (.base 7 .none) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209da4.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209da8 (o : Ordinary r) (h : Reached r k root 0x209da8)
    {v : BitVec 8} (eq : R r k 7 + 0x3 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209dac 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x3) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x3) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209dac
    (movzx_r32_m8_effect_step_data 0x209da8 0 (.base 7 (.d8 0x3)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x209da8 0 (.base 7 (.d8 0x3)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209da8.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209dac (o : Ordinary r) (h : Reached r k root 0x209dac) :
    Put r k root 0x209dae 0 (mergeGPR 8 ((R r k 0).setWidth 8 &&& 0xfe) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209dae
    (and_al_imm8_effect_step 0x209dac 0xfe)
    (and_al_imm8_effect_exact 0x209dac 0xfe)
    h.pc code209dac.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209dae (o : Ordinary r) (h : Reached r k root 0x209dae) :
    Put r k root 0x209db0 0 (((R r k 0).setWidth 32 + (R r k 3).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209db0
    (add_r32_r32_effect_step 0x209dae 0xd8 rfl)
    (add_r32_r32_effect_exact 0x209dae 0xd8 rfl)
    h.pc code209dae.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209db0 (o : Ordinary r) (h : Reached r k root 0x209db0)
    (eq : R r k 7 + 0x3 = a) (wr0 : Writable (M r k) a 1) :
    Written r k root 0x209db3 a ((R r k 0).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 7 + 0x3) 1 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209db3 ((R r k 0).setWidth 8) wr
    (mov_m8_r8_effect_step_data 0x209db0 0 (by decide) (.base 7 (.d8 0x3)) (by decide) rfl rfl)
    (mov_m8_r8_effect_exact_data 0x209db0 0 (by decide) (.base 7 (.d8 0x3)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209db0.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209db3 (o : Ordinary r) (h : Reached r k root 0x209db3) :
    Put r k root 0x209db6 0 (((R r k 13).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209db6
    (mov_r32_r32_rex_effect_step 0x209db3 0x44 0xe8 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x209db3 0x44 0xe8 (by decide) rfl)
    h.pc code209db3.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209db6 (o : Ordinary r) (h : Reached r k root 0x209db6) :
    Put r k root 0x209db9 0 (((R r k 0).setWidth 32 <<< 0x6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209db9
    (shl_r32_imm8_effect_step 0x209db6 0xe0 0x6 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209db6 0xe0 0x6 rfl rfl)
    h.pc code209db6.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209db9 (o : Ordinary r) (h : Reached r k root 0x209db9)
    (eq : R r k 0 + 0x1601000 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209dc1 a ((R r k 13).setWidth 16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + 0x1601000) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209dc1 ((R r k 13).setWidth 16) wr
    (mov_m16_r16_rex_effect_step_data 0x209db9 0x44 (by decide) 5 (.base 0 (.d32 0x1601000)) (by decide) rfl rfl)
    (mov_m16_r16_rex_effect_exact_data 0x209db9 0x44 (by decide) 5 (.base 0 (.d32 0x1601000)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209db9.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209dc1 (o : Ordinary r) (h : Reached r k root 0x209dc1)
    {v : BitVec 8} (eq : R r k 7 + 0x2 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209dc5 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x2) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x2) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209dc5
    (movzx_r32_m8_effect_step_data 0x209dc1 1 (.base 7 (.d8 0x2)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x209dc1 1 (.base 7 (.d8 0x2)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209dc1.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209dc5 (o : Ordinary r) (h : Reached r k root 0x209dc5)
    (eq : R r k 0 + 0x1601002 = a) (wr0 : Writable (M r k) a 1) :
    Written r k root 0x209dcb a ((R r k 1).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + 0x1601002) 1 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209dcb ((R r k 1).setWidth 8) wr
    (mov_m8_r8_effect_step_data 0x209dc5 1 (by decide) (.base 0 (.d32 0x1601002)) (by decide) rfl rfl)
    (mov_m8_r8_effect_exact_data 0x209dc5 1 (by decide) (.base 0 (.d32 0x1601002)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209dc5.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209dcb (o : Ordinary r) (h : Reached r k root 0x209dcb) :
    Put r k root 0x209dd1 0 (R r k 0 ||| 0x1601000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209dd1
    (or_rax_imm32_effect_step 0x209dcb 0x48 0x1601000 (by decide))
    (or_rax_imm32_effect_exact 0x209dcb 0x48 0x1601000 (by decide))
    h.pc code209dcb.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209dd1 (o : Ordinary r) (h : Reached r k root 0x209dd1) :
    Put r k root 0x209dd6 1 (0x1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209dd6
    (mov_r32_imm32_effect_step 0x209dd1 0xb9 (by unfold MovImmOpcode; decide) 0x1)
    (mov_r32_imm32_effect_exact 0x209dd1 0xb9 (by unfold MovImmOpcode; decide) 0x1)
    h.pc code209dd1.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209dd6 (o : Ordinary r) (h : Reached r k root 0x209dd6) :
    Keep r k root 0x209de0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209de0
    (nop_m_effect_step 0x209dd6 [0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x209dd6 [0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
    h.pc code209dd6.slice rfl rfl
  exact keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

theorem op209de0 (o : Ordinary r) (h : Reached r k root 0x209de0)
    {v : BitVec 32} (eq : R r k 7 + (R r k 1 <<< 2) + 0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x209de3 2 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 1 <<< 2) + 0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 1 <<< 2) + 0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209de3
    (mov_r32_m32_low_effect_step_data 0x209de0 2 (.sib 7 (some 1) 2 .none) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x209de0 2 (.sib 7 (some 1) 2 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209de0.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op209de3 (o : Ordinary r) (h : Reached r k root 0x209de3)
    (eq : R r k 0 + (R r k 1 <<< 2) + 0 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209de6 a ((R r k 2).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 0 + (R r k 1 <<< 2) + 0) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209de6 ((R r k 2).setWidth 32) wr
    (mov_m32_r32_low_effect_step_data 0x209de3 2 (.sib 0 (some 1) 2 .none) (by decide) rfl rfl)
    (mov_m32_r32_low_effect_exact_data 0x209de3 2 (.sib 0 (some 1) 2 .none) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209de3.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32R32LowEffect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209de6 (o : Ordinary r) (h : Reached r k root 0x209de6) :
    Put r k root 0x209de9 1 (R r k 1 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209de9
    (inc_r64_effect_step 0x209de6 0x48 0xc1 (by decide) rfl rfl)
    (inc_r64_effect_exact 0x209de6 0x48 0xc1 (by decide) rfl rfl)
    h.pc code209de6.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209de9 (o : Ordinary r) (h : Reached r k root 0x209de9) :
    Keep r k root 0x209ded ∧
    flags (stage r (k+1)) = cmpSpec (R r k 1) (0x10) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209ded
    (cmp_r64_imm8_effect_step 0x209de9 0x48 0xf9 0x10 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x209de9 0x48 0xf9 0x10 (by decide) rfl rfl)
    h.pc code209de9.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 1) (0x10)
  exact exactFlags e.flags

theorem op209ded (o : Ordinary r) (h : Reached r k root 0x209ded) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x209de0 else 0x209def) :=
  cond8 o h 5 0xf1 b flag code209ded.slice (by decide)

theorem op209def (o : Ordinary r) (h : Reached r k root 0x209def)
    {v : BitVec 8} (eq : R r k 7 + 0x3 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209df3 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + 0x3) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + 0x3) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209df3
    (movzx_r32_m8_effect_step_data 0x209def 0 (.base 7 (.d8 0x3)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x209def 0 (.base 7 (.d8 0x3)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209def.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209df3 (o : Ordinary r) (h : Reached r k root 0x209df3) :
    Put r k root 0x209df6 1 (((R r k 13).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209df6
    (mov_r32_r32_rex_effect_step 0x209df3 0x44 0xe9 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x209df3 0x44 0xe9 (by decide) rfl)
    h.pc code209df3.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209df6 (o : Ordinary r) (h : Reached r k root 0x209df6) :
    Put r k root 0x209df9 1 (((R r k 1).setWidth 32 <<< 0x6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209df9
    (shl_r32_imm8_effect_step 0x209df6 0xe1 0x6 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209df6 0xe1 0x6 rfl rfl)
    h.pc code209df6.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209df9 (o : Ordinary r) (h : Reached r k root 0x209df9)
    (eq : R r k 6 + (R r k 1 <<< 0) + 0x3 = a) (wr0 : Writable (M r k) a 1) :
    Written r k root 0x209dfd a ((R r k 0).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + (R r k 1 <<< 0) + 0x3) 1 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209dfd ((R r k 0).setWidth 8) wr
    (mov_m8_r8_effect_step_data 0x209df9 0 (by decide) (.sib 6 (some 1) 0 (.d8 0x3)) (by decide) rfl rfl)
    (mov_m8_r8_effect_exact_data 0x209df9 0 (by decide) (.sib 6 (some 1) 0 (.d8 0x3)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209df9.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209dfd (o : Ordinary r) (h : Reached r k root 0x209dfd)
    {v : BitVec 32} (eq : 0x62a9e0 = a) (rd0 : Backed (M r k) a 4) (dataEq : D r k a 32 = v) :
    Put r k root 0x209e03 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e0) 4 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e0) 32 = v := by
    rw [Backed.load (n := 32) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209e03
    (mov_r32_m32_low_effect_step_data 0x209dfd 0 (.rip 0x420bdd) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x209dfd 0 (.rip 0x420bdd) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209dfd.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209e03 (o : Ordinary r) (h : Reached r k root 0x209e03) :
    Put r k root 0x209e05 0 (((R r k 0).setWidth 32 + 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e05
    (inc_r32_effect_step 0x209e03 0xc0 rfl rfl)
    (inc_r32_effect_exact 0x209e03 0xc0 rfl rfl)
    h.pc code209e03.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209e05 (o : Ordinary r) (h : Reached r k root 0x209e05)
    (eq : 0x62a9e0 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209e0c a ((R r k 0).setWidth 16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (0x62a9e0) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209e0c ((R r k 0).setWidth 16) wr
    (mov_m16_r16_effect_step_data 0x209e05 0 (.rip 0x420bd4) (by decide) rfl rfl)
    (mov_m16_r16_effect_exact_data 0x209e05 0 (.rip 0x420bd4) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209e05.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209e0c (o : Ordinary r) (h : Reached r k root 0x209e0c) :
    Put r k root 0x209e0f 0 (((R r k 0).setWidth 16).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e0f
    (movzx_r32_r16_effect_step 0x209e0c 0xc0 rfl)
    (movzx_r32_r16_effect_exact 0x209e0c 0xc0 rfl)
    h.pc code209e0c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209e0f (o : Ordinary r) (h : Reached r k root 0x209e0f) :
    Put r k root 0x209e14 1 (0xa800002c) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e14
    (mov_r32_imm32_effect_step 0x209e0f 0xb9 (by unfold MovImmOpcode; decide) 0xa800002c)
    (mov_r32_imm32_effect_exact 0x209e0f 0xb9 (by unfold MovImmOpcode; decide) 0xa800002c)
    h.pc code209e0f.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209e14 (o : Ordinary r) (h : Reached r k root 0x209e14)
    (eq : R r k 1 + 0 = a) (bar : Bar a) (map : BarMap r k a) :
    Written r k root 0x209e16 a ((R r k 0).setWidth 32) :=
  ringBar o h (.base 1 .none) (by decide) rfl rfl 0 code209e14.slice eq bar map

theorem op209e16 (o : Ordinary r) (h : Reached r k root 0x209e16)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x206d60 a 0x209e1b ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffcf45 code209e16.slice (by decide)

theorem op209e1b (o : Ordinary r) (h : Reached r k root 0x209e1b) :
    Put r k root 0x209e20 1 (0x1601000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e20
    (mov_r32_imm32_effect_step 0x209e1b 0xb9 (by unfold MovImmOpcode; decide) 0x1601000)
    (mov_r32_imm32_effect_exact 0x209e1b 0xb9 (by unfold MovImmOpcode; decide) 0x1601000)
    h.pc code209e1b.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209e20 (o : Ordinary r) (h : Reached r k root 0x209e20) :
    Put r k root 0x209e23 2 (R r k 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e23
    (mov_r64_r64_effect_step 0x209e20 0x4c 0xea (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209e20 0x4c 0xea (by decide) rfl)
    h.pc code209e20.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op209e23 (o : Ordinary r) (h : Reached r k root 0x209e23) :
    Put r k root 0x209e26 13 (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e26
    (mov_r64_r64_effect_step 0x209e23 0x49 0xc5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x209e23 0x49 0xc5 (by decide) rfl)
    h.pc code209e23.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op209e26 (o : Ordinary r) (h : Reached r k root 0x209e26) :
    Put r k root 0x209e28 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e28
    (xor_r32_r32_effect_step 0x209e26 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x209e26 0xc0 rfl)
    h.pc code209e26.slice rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209e28 (o : Ordinary r) (h : Reached r k root 0x209e28) :
    Keep r k root 0x209e2b ∧
    cc (stage r (k+1)) 4 = decide ((R r k 14).setWidth 32 &&& (R r k 14).setWidth 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e2b
    (test_r32_r32_rex_effect_step 0x209e28 0x45 0xf6 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x209e28 0x45 0xf6 (by decide) rfl)
    h.pc code209e28.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 14).setWidth 32 &&& (R r k 14).setWidth 32) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209e2b (o : Ordinary r) (h : Reached r k root 0x209e2b) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209f18 else 0x209e31) :=
  cond32 o h 4 0xe7 b flag code209e2b.slice (by decide)

theorem op209e31 (o : Ordinary r) (h : Reached r k root 0x209e31)
    (eq : R r k 5 + 0xffffffffffffffc8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209e35 a (R r k 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffc8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209e35 (R r k 12) wr
    (mov_m64_r64_effect_step_data 0x209e31 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209e31 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209e31.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209e35 (o : Ordinary r) (h : Reached r k root 0x209e35)
    (eq : R r k 5 + 0xffffffffffffffd0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209e39 a (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 5 + 0xffffffffffffffd0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209e39 (R r k 2) wr
    (mov_m64_r64_effect_step_data 0x209e35 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209e35 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209e35.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209e39 (o : Ordinary r) (h : Reached r k root 0x209e39) :
    Put r k root 0x209e3b 0 (((R r k 2).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e3b
    (mov_r32_r32_effect_step 0x209e39 0xd0 rfl)
    (mov_r32_r32_effect_exact 0x209e39 0xd0 rfl)
    h.pc code209e39.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209e3b (o : Ordinary r) (h : Reached r k root 0x209e3b) :
    Put r k root 0x209e3e 0 (((R r k 0).setWidth 32 <<< 0x6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e3e
    (shl_r32_imm8_effect_step 0x209e3b 0xe0 0x6 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209e3b 0xe0 0x6 rfl rfl)
    h.pc code209e3b.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209e3e (o : Ordinary r) (h : Reached r k root 0x209e3e) :
    Put r k root 0x209e42 12 (R r k 1 + (R r k 0 <<< 0) + 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e42
    (lea_r64_effect_step 0x209e3e 0x4c (by decide) 4 (.sib 1 (some 0) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x209e3e 0x4c (by decide) 4 (.sib 1 (some 0) 0 .none) (by decide) rfl rfl)
    h.pc code209e3e.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem op209e42 (o : Ordinary r) (h : Reached r k root 0x209e42) :
    Put r k root 0x209e49 12 (R r k 12 + 0x1003) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e49
    (add_r64_imm32_effect_step 0x209e42 0x49 0xc4 0x1003 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x209e42 0x49 0xc4 0x1003 (by decide) rfl rfl)
    h.pc code209e42.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem op209e49 (o : Ordinary r) (h : Reached r k root 0x209e49) :
    Put r k root 0x209e4c 14 (((R r k 14).setWidth 32 - 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e4c
    (dec_r32_rex_effect_step 0x209e49 0x41 0xce (by decide) rfl rfl)
    (dec_r32_rex_effect_exact 0x209e49 0x41 0xce (by decide) rfl rfl)
    h.pc code209e49.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem op209e4c (o : Ordinary r) (h : Reached r k root 0x209e4c) :
    Keep r k root 0x209e50 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e50
    (nop_m_effect_step 0x209e4c [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x209e4c [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) rfl rfl)
    h.pc code209e4c.slice rfl rfl
  exact keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

theorem op209e50 (o : Ordinary r) (h : Reached r k root 0x209e50)
    {v : BitVec 8} (eq : R r k 12 + 0 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209e55 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 12 + 0) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 12 + 0) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209e55
    (movzx_r32_m8_rex_effect_step_data 0x209e50 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x209e50 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209e50.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209e55 (o : Ordinary r) (h : Reached r k root 0x209e55) :
    Put r k root 0x209e58 0 (((R r k 0).setWidth 32 &&& 0x1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e58
    (and_r32_imm8_effect_step 0x209e55 0xe0 0x1 rfl rfl)
    (and_r32_imm8_effect_exact 0x209e55 0xe0 0x1 rfl rfl)
    h.pc code209e55.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209e58 (o : Ordinary r) (h : Reached r k root 0x209e58) :
    Keep r k root 0x209e5a ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 3).setWidth 32) ((R r k 0).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e5a
    (cmp_r32_r32_effect_step 0x209e58 0xc3 rfl)
    (cmp_r32_r32_effect_exact 0x209e58 0xc3 rfl)
    h.pc code209e58.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 3).setWidth 32) ((R r k 0).setWidth 32)
  exact exactFlags e.flags

theorem op209e5a (o : Ordinary r) (h : Reached r k root 0x209e5a) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209e7d else 0x209e5c) :=
  cond8 o h 4 0x21 b flag code209e5a.slice (by decide)

theorem op209e5c (o : Ordinary r) (h : Reached r k root 0x209e5c)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x206d60 a 0x209e61 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0xffffceff code209e5c.slice (by decide)

theorem op209e61 (o : Ordinary r) (h : Reached r k root 0x209e61) :
    Put r k root 0x209e64 0 (R r k 0 - R r k 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e64
    (sub_r64_r64_effect_step 0x209e61 0x4c 0xe8 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x209e61 0x4c 0xe8 (by decide) rfl)
    h.pc code209e61.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209e64 (o : Ordinary r) (h : Reached r k root 0x209e64) :
    Put r k root 0x209e68 14 (((R r k 14).setWidth 32 - 0x1).setWidth 64) ∧
    cc (stage r (k+1)) 2 = decide (((R r k 14).setWidth 32).toNat < 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e68
    (sub_r32_imm8_rex_effect_step 0x209e64 0x41 0xee 0x1 (by decide) rfl rfl)
    (sub_r32_imm8_rex_effect_exact 0x209e64 0x41 0xee 0x1 (by decide) rfl rfl)
    h.pc code209e64.slice rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 2 = _
  rw [cc,condHolds_2]
  exact congrArg StatusFlags.CF (exactFlags e.flags)

theorem op209e68 (o : Ordinary r) (h : Reached r k root 0x209e68) :
    Put r k root 0x209e6b 1 (mergeGPR 8 (if cc (stage r k) 2 then 1 else 0) (R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e6b
    (setcc_r8_effect_step 0x209e68 2 0xc1 rfl (by decide) (cc (stage r k) 2))
    (setcc_r8_effect_exact 0x209e68 2 0xc1 rfl (by decide) (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ code209e68.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209e6b (o : Ordinary r) (h : Reached r k root 0x209e6b) :
    Keep r k root 0x209e6e ∧
    flags (stage r (k+1)) = cmpSpec (R r k 0) (R r k 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e6e
    (cmp_r64_r64_effect_step 0x209e6b 0x4c 0xf8 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x209e6b 0x4c 0xf8 (by decide) rfl)
    h.pc code209e6b.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 0) (R r k 15)
  exact exactFlags e.flags

theorem op209e6e (o : Ordinary r) (h : Reached r k root 0x209e6e) (b : Bool)
    (flag : cc (stage r k) 3 = b) : Keep r k root (if b then 0x209f16 else 0x209e74) :=
  cond32 o h 3 0xa2 b flag code209e6e.slice (by decide)

theorem op209e74 (o : Ordinary r) (h : Reached r k root 0x209e74) :
    Keep r k root 0x209e76 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 1).setWidth 8 &&& (R r k 1).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e76
    (test_r8_r8_effect_step 0x209e74 0xc9 rfl (by decide) (by decide))
    (test_r8_r8_effect_exact 0x209e74 0xc9 rfl (by decide) (by decide))
    h.pc code209e74.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 1).setWidth 8 &&& (R r k 1).setWidth 8) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209e76 (o : Ordinary r) (h : Reached r k root 0x209e76) (b : Bool)
    (flag : cc (stage r k) 4 = b) : Keep r k root (if b then 0x209e50 else 0x209e78) :=
  cond8 o h 4 0xd8 b flag code209e76.slice (by decide)

theorem op209e78 (o : Ordinary r) (h : Reached r k root 0x209e78) :
    Keep r k root 0x209f16 :=
  jump32 o h 0x99 code209e78.slice (by decide)

theorem op209e7d (o : Ordinary r) (h : Reached r k root 0x209e7d)
    {v : BitVec 64} (eq : R r k 5 + 0xffffffffffffffd0 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209e81 8 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 5 + 0xffffffffffffffd0) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 5 + 0xffffffffffffffd0) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209e81
    (mov_r64_m64_effect_step_data 0x209e7d 0x4c (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209e7d 0x4c (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209e7d.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op209e81 (o : Ordinary r) (h : Reached r k root 0x209e81) :
    Put r k root 0x209e84 0 (((R r k 8).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e84
    (mov_r32_r32_rex_effect_step 0x209e81 0x44 0xc0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x209e81 0x44 0xc0 (by decide) rfl)
    h.pc code209e81.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209e84 (o : Ordinary r) (h : Reached r k root 0x209e84) :
    Put r k root 0x209e87 0 (((R r k 0).setWidth 32 <<< 0x6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e87
    (shl_r32_imm8_effect_step 0x209e84 0xe0 0x6 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209e84 0xe0 0x6 rfl rfl)
    h.pc code209e84.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209e87 (o : Ordinary r) (h : Reached r k root 0x209e87) :
    Put r k root 0x209e8c 7 (0x1601000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209e8c
    (mov_r32_imm32_effect_step 0x209e87 0xbf (by unfold MovImmOpcode; decide) 0x1601000)
    (mov_r32_imm32_effect_exact 0x209e87 0xbf (by unfold MovImmOpcode; decide) 0x1601000)
    h.pc code209e87.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op209e8c (o : Ordinary r) (h : Reached r k root 0x209e8c)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1000 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209e94 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1000) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1000) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209e94
    (mov_r64_m64_effect_step_data 0x209e8c 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1000)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209e8c 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1000)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209e8c.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209e94 (o : Ordinary r) (h : Reached r k root 0x209e94)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1008 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209e9c 2 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1008) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1008) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209e9c
    (mov_r64_m64_effect_step_data 0x209e94 0x48 (by decide) 2 (.sib 7 (some 0) 0 (.d32 0x1008)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209e94 0x48 (by decide) 2 (.sib 7 (some 0) 0 (.d32 0x1008)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209e94.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op209e9c (o : Ordinary r) (h : Reached r k root 0x209e9c)
    {v : BitVec 64} (eq : R r k 5 + 0xffffffffffffffc8 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209ea0 6 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 5 + 0xffffffffffffffc8) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 5 + 0xffffffffffffffc8) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209ea0
    (mov_r64_m64_effect_step_data 0x209e9c 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209e9c 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209e9c.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op209ea0 (o : Ordinary r) (h : Reached r k root 0x209ea0)
    (eq : R r k 6 + 0 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209ea3 a (R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209ea3 (R r k 1) wr
    (mov_m64_r64_effect_step_data 0x209ea0 0x48 (by decide) 1 (.base 6 .none) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209ea0 0x48 (by decide) 1 (.base 6 .none) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209ea0.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209ea3 (o : Ordinary r) (h : Reached r k root 0x209ea3)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1038 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209eab 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1038) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1038) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209eab
    (mov_r64_m64_effect_step_data 0x209ea3 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1038)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209ea3 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1038)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209ea3.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209eab (o : Ordinary r) (h : Reached r k root 0x209eab)
    (eq : R r k 6 + 0x38 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209eaf a (R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x38) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209eaf (R r k 1) wr
    (mov_m64_r64_effect_step_data 0x209eab 0x48 (by decide) 1 (.base 6 (.d8 0x38)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209eab 0x48 (by decide) 1 (.base 6 (.d8 0x38)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209eab.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209eaf (o : Ordinary r) (h : Reached r k root 0x209eaf)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1030 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209eb7 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1030) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1030) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209eb7
    (mov_r64_m64_effect_step_data 0x209eaf 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1030)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209eaf 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1030)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209eaf.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209eb7 (o : Ordinary r) (h : Reached r k root 0x209eb7)
    (eq : R r k 6 + 0x30 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209ebb a (R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x30) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209ebb (R r k 1) wr
    (mov_m64_r64_effect_step_data 0x209eb7 0x48 (by decide) 1 (.base 6 (.d8 0x30)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209eb7 0x48 (by decide) 1 (.base 6 (.d8 0x30)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209eb7.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209ebb (o : Ordinary r) (h : Reached r k root 0x209ebb)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1028 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209ec3 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1028) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1028) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209ec3
    (mov_r64_m64_effect_step_data 0x209ebb 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1028)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209ebb 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1028)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209ebb.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209ec3 (o : Ordinary r) (h : Reached r k root 0x209ec3)
    (eq : R r k 6 + 0x28 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209ec7 a (R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x28) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209ec7 (R r k 1) wr
    (mov_m64_r64_effect_step_data 0x209ec3 0x48 (by decide) 1 (.base 6 (.d8 0x28)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209ec3 0x48 (by decide) 1 (.base 6 (.d8 0x28)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209ec3.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209ec7 (o : Ordinary r) (h : Reached r k root 0x209ec7)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1020 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209ecf 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1020) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1020) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209ecf
    (mov_r64_m64_effect_step_data 0x209ec7 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1020)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209ec7 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1020)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209ec7.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209ecf (o : Ordinary r) (h : Reached r k root 0x209ecf)
    (eq : R r k 6 + 0x20 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209ed3 a (R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x20) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209ed3 (R r k 1) wr
    (mov_m64_r64_effect_step_data 0x209ecf 0x48 (by decide) 1 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209ecf 0x48 (by decide) 1 (.base 6 (.d8 0x20)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209ecf.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209ed3 (o : Ordinary r) (h : Reached r k root 0x209ed3)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1018 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209edb 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1018) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1018) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209edb
    (mov_r64_m64_effect_step_data 0x209ed3 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1018)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209ed3 0x48 (by decide) 1 (.sib 7 (some 0) 0 (.d32 0x1018)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209ed3.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209edb (o : Ordinary r) (h : Reached r k root 0x209edb)
    (eq : R r k 6 + 0x18 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209edf a (R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x18) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209edf (R r k 1) wr
    (mov_m64_r64_effect_step_data 0x209edb 0x48 (by decide) 1 (.base 6 (.d8 0x18)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209edb 0x48 (by decide) 1 (.base 6 (.d8 0x18)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209edb.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209edf (o : Ordinary r) (h : Reached r k root 0x209edf)
    {v : BitVec 64} (eq : R r k 7 + (R r k 0 <<< 0) + 0x1010 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x209ee7 0 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 7 + (R r k 0 <<< 0) + 0x1010) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 7 + (R r k 0 <<< 0) + 0x1010) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209ee7
    (mov_r64_m64_effect_step_data 0x209edf 0x48 (by decide) 0 (.sib 7 (some 0) 0 (.d32 0x1010)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x209edf 0x48 (by decide) 0 (.sib 7 (some 0) 0 (.d32 0x1010)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209edf.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209ee7 (o : Ordinary r) (h : Reached r k root 0x209ee7)
    (eq : R r k 6 + 0x10 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209eeb a (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x10) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209eeb (R r k 0) wr
    (mov_m64_r64_effect_step_data 0x209ee7 0x48 (by decide) 0 (.base 6 (.d8 0x10)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209ee7 0x48 (by decide) 0 (.base 6 (.d8 0x10)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209ee7.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209eeb (o : Ordinary r) (h : Reached r k root 0x209eeb)
    (eq : R r k 6 + 0x8 = a) (wr0 : Writable (M r k) a 8) :
    Written r k root 0x209eef a (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 6 + 0x8) 8 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209eef (R r k 2) wr
    (mov_m64_r64_effect_step_data 0x209eeb 0x48 (by decide) 2 (.base 6 (.d8 0x8)) (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data 0x209eeb 0x48 (by decide) 2 (.base 6 (.d8 0x8)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209eeb.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209eef (o : Ordinary r) (h : Reached r k root 0x209eef)
    {v : BitVec 16} (eq : R r k 6 + 0 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x209ef2 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209ef2
    (movzx_r32_m16_effect_step_data 0x209eef 0 (.base 6 .none) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x209eef 0 (.base 6 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209eef.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209ef2 (o : Ordinary r) (h : Reached r k root 0x209ef2) :
    Keep r k root 0x209ef5 ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 8).setWidth 32) ((R r k 0).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209ef5
    (cmp_r32_r32_rex_effect_step 0x209ef2 0x41 0xc0 (by decide) rfl)
    (cmp_r32_r32_rex_effect_exact 0x209ef2 0x41 0xc0 (by decide) rfl)
    h.pc code209ef2.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 8).setWidth 32) ((R r k 0).setWidth 32)
  exact exactFlags e.flags

theorem op209ef5 (o : Ordinary r) (h : Reached r k root 0x209ef5) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x209f16 else 0x209ef7) :=
  cond8 o h 5 0x1f b flag code209ef5.slice (by decide)

theorem op209ef7 (o : Ordinary r) (h : Reached r k root 0x209ef7)
    {v : BitVec 8} (eq : R r k 6 + 0x3 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209efb 0 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x3) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x3) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209efb
    (movzx_r32_m8_effect_step_data 0x209ef7 0 (.base 6 (.d8 0x3)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x209ef7 0 (.base 6 (.d8 0x3)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209ef7.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209efb (o : Ordinary r) (h : Reached r k root 0x209efb) :
    Keep r k root 0x209efd ∧
    flags (stage r (k+1)) = cmpSpec ((R r k 3).setWidth 32) ((R r k 0).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209efd
    (cmp_r32_r32_effect_step 0x209efb 0xc3 rfl)
    (cmp_r32_r32_effect_exact 0x209efb 0xc3 rfl)
    h.pc code209efb.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec ((R r k 3).setWidth 32) ((R r k 0).setWidth 32)
  exact exactFlags e.flags

theorem op209efd (o : Ordinary r) (h : Reached r k root 0x209efd) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x209f16 else 0x209eff) :=
  cond8 o h 5 0x17 b flag code209efd.slice (by decide)

theorem op209eff (o : Ordinary r) (h : Reached r k root 0x209eff)
    {v : BitVec 8} (eq : R r k 6 + 0x2 = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Keep r k root 0x209f03 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x2) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x2) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209f03
    (cmp_m8_imm8_effect_step_data 0x209eff (.base 6 (.d8 0x2)) (by decide) rfl rfl 0x0)
    (cmp_m8_imm8_effect_exact_data 0x209eff (.base 6 (.d8 0x2)) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code209eff.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op209f03 (o : Ordinary r) (h : Reached r k root 0x209f03) :
    Put r k root 0x209f08 0 (0x0) ∧
    ∀ j, cc (stage r (k+1)) j = cc (stage r k) j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209f08
    (mov_r32_imm32_effect_step 0x209f03 0xb8 (by unfold MovImmOpcode; decide) 0x0)
    (mov_r32_imm32_effect_exact 0x209f03 0xb8 (by unfold MovImmOpcode; decide) 0x0)
    h.pc code209f03.slice rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  intro j
  change cc t j = _
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op209f08 (o : Ordinary r) (h : Reached r k root 0x209f08) (b : Bool)
    (flag : cc (stage r k) 5 = b) : Keep r k root (if b then 0x209f18 else 0x209f0a) :=
  cond8 o h 5 0xe b flag code209f08.slice (by decide)

theorem op209f0a (o : Ordinary r) (h : Reached r k root 0x209f0a) :
    Put r k root 0x209f0c 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209f0c
    (xor_r32_r32_effect_step 0x209f0a 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x209f0a 0xc0 rfl)
    h.pc code209f0a.slice rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209f0c (o : Ordinary r) (h : Reached r k root 0x209f0c)
    {v : BitVec 16} (eq : R r k 6 + 0x4 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Keep r k root 0x209f11 ∧
    flags (stage r (k+1)) = cmpSpec (v) (0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (R r k 6 + 0x4) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (R r k 6 + 0x4) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209f11
    (cmp_m16_imm8_effect_step_data 0x209f0c (.base 6 (.d8 0x4)) (by decide) rfl rfl 0x0)
    (cmp_m16_imm8_effect_exact_data 0x209f0c (.base 6 (.d8 0x4)) (by decide) rfl rfl 0x0)
    ⟨h.pc,rd.limit,rd⟩ code209f0c.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (v) (0x0)
  rw [←read]
  exact exactFlags e.flags

theorem op209f11 (o : Ordinary r) (h : Reached r k root 0x209f11) :
    Put r k root 0x209f14 0 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209f14
    (setcc_r8_effect_step 0x209f11 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    (setcc_r8_effect_exact 0x209f11 4 0xc0 rfl (by decide) (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code209f11.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op209f14 (o : Ordinary r) (h : Reached r k root 0x209f14) :
    Keep r k root 0x209f18 :=
  jump8 o h 0x2 code209f14.slice (by decide)

theorem op209f16 (o : Ordinary r) (h : Reached r k root 0x209f16) :
    Put r k root 0x209f18 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209f18
    (xor_r32_r32_effect_step 0x209f16 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x209f16 0xc0 rfl)
    h.pc code209f16.slice rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op209f18 (o : Ordinary r) (h : Reached r k root 0x209f18) :
    Put r k root 0x209f1c 4 (R r k 4 + 0x18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209f1c
    (add_r64_imm8_effect_step 0x209f18 0x48 0xc4 0x18 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x209f18 0x48 0xc4 0x18 (by decide) rfl rfl)
    h.pc code209f18.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op209f1c (o : Ordinary r) (h : Reached r k root 0x209f1c)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209f1d sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code209f1c.slice

theorem op209f1d (o : Ordinary r) (h : Reached r k root 0x209f1d)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209f1f sp 12 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5c (by unfold PopOpcode; decide) (by decide) code209f1d.slice

theorem op209f1f (o : Ordinary r) (h : Reached r k root 0x209f1f)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209f21 sp 13 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code209f1f.slice

theorem op209f21 (o : Ordinary r) (h : Reached r k root 0x209f21)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209f23 sp 14 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5e (by unfold PopOpcode; decide) (by decide) code209f21.slice

theorem op209f23 (o : Ordinary r) (h : Reached r k root 0x209f23)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209f25 sp 15 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5f (by unfold PopOpcode; decide) (by decide) code209f23.slice

theorem op209f25 (o : Ordinary r) (h : Reached r k root 0x209f25)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209f26 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code209f25.slice

theorem op209f26 (o : Ordinary r) (h : Reached r k root 0x209f26)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code209f26.slice

end JobChannel.HTTPS.Agent.Low.NicAdmin
