import Harness.Proofs.NicSysBar
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Or.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple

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

theorem op209817 (o : Ordinary r) (h : Reached r k root 0x209817)
    {v : BitVec 16} (eq : 0x62a9e8 = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x20981e a (v + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9e8) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9e8) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  have wr : Writable (stage r k).external.ram (0x62a9e8) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20981e (memLoad (stage r k).external (0x62a9e8) 16 + 1) wr
    (inc_m16_effect_step_data 0x209817 (.rip 0x4211ca) (by decide) rfl rfl)
    (inc_m16_effect_exact_data 0x209817 (.rip 0x4211ca) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root,rd⟩ code209817.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [read] at st
  rw [←eq] at low ⊢
  exact written o h.covered st low

theorem op20981e (o : Ordinary r) (h : Reached r k root 0x20981e) :
    Put r k root 0x209821 1 (((R r k 14).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209821
    (mov_r32_r32_rex_effect_step 0x20981e 0x44 0xf1 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x20981e 0x44 0xf1 (by decide) rfl)
    h.pc code20981e.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209821 (o : Ordinary r) (h : Reached r k root 0x209821) :
    Put r k root 0x209824 1 (((R r k 1).setWidth 32 <<< 0xb).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209824
    (shl_r32_imm8_effect_step 0x209821 0xe1 0xb rfl rfl)
    (shl_r32_imm8_effect_exact 0x209821 0xe1 0xb rfl rfl)
    h.pc code209821.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op209824 (o : Ordinary r) (h : Reached r k root 0x209824) :
    Put r k root 0x20982a 1 (((R r k 1).setWidth 32 + 0x1610000).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20982a
    (add_r32_imm32_effect_step 0x209824 0xc1 0x1610000 rfl rfl)
    (add_r32_imm32_effect_exact 0x209824 0xc1 0x1610000 rfl rfl)
    h.pc code209824.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20982a (o : Ordinary r) (h : Reached r k root 0x20982a)
    {v : BitVec 8} (eq : 0x62a9ea = a) (rd0 : Backed (M r k) a 1) (dataEq : D r k a 8 = v) :
    Put r k root 0x209831 2 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9ea) 1 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9ea) 8 = v := by
    rw [Backed.load (n := 8) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209831
    (movzx_r32_m8_effect_step_data 0x20982a 2 (.rip 0x4211b9) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x20982a 2 (.rip 0x4211b9) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20982a.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op209831 (o : Ordinary r) (h : Reached r k root 0x209831) :
    Put r k root 0x209834 2 (((R r k 2).setWidth 32 <<< 0x4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209834
    (shl_r32_imm8_effect_step 0x209831 0xe2 0x4 rfl rfl)
    (shl_r32_imm8_effect_exact 0x209831 0xe2 0x4 rfl rfl)
    h.pc code209831.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op209834 (o : Ordinary r) (h : Reached r k root 0x209834)
    (eq : R r k 13 + (R r k 2 <<< 0) + 0x1000 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x20983f a (0x800#16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 13 + (R r k 2 <<< 0) + 0x1000) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20983f (0x800#16) wr
    (mov_m16_imm16_rex_effect_step_data 0x209834 0x41 (by decide) (.sib 13 (some 2) 0 (.d32 0x1000)) (by decide) rfl rfl 0x800)
    (mov_m16_imm16_rex_effect_exact_data 0x209834 0x41 (by decide) (.sib 13 (some 2) 0 (.d32 0x1000)) (by decide) rfl rfl 0x800)
    ⟨h.pc,wr.valid root⟩ code209834.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20983f (o : Ordinary r) (h : Reached r k root 0x20983f)
    (eq : R r k 13 + (R r k 2 <<< 0) + 0x1004 = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209848 a ((R r k 14).setWidth 16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 13 + (R r k 2 <<< 0) + 0x1004) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209848 ((R r k 14).setWidth 16) wr
    (mov_m16_r16_rex_effect_step_data 0x20983f 0x45 (by decide) 6 (.sib 13 (some 2) 0 (.d32 0x1004)) (by decide) rfl rfl)
    (mov_m16_r16_rex_effect_exact_data 0x20983f 0x45 (by decide) 6 (.sib 13 (some 2) 0 (.d32 0x1004)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code20983f.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209848 (o : Ordinary r) (h : Reached r k root 0x209848)
    (eq : R r k 13 + (R r k 2 <<< 0) + 0x1008 = a) (wr0 : Writable (M r k) a 4) :
    Written r k root 0x209850 a ((R r k 1).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 13 + (R r k 2 <<< 0) + 0x1008) 4 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209850 ((R r k 1).setWidth 32) wr
    (mov_m32_r32_effect_step_data 0x209848 0x41 (by decide) 1 (.sib 13 (some 2) 0 (.d32 0x1008)) (by decide) rfl rfl)
    (mov_m32_r32_effect_exact_data 0x209848 0x41 (by decide) 1 (.sib 13 (some 2) 0 (.d32 0x1008)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209848.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op209850 (o : Ordinary r) (h : Reached r k root 0x209850)
    (eq : R r k 13 + (R r k 2 <<< 0) + 0x100c = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x20985b a (0x0#16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 13 + (R r k 2 <<< 0) + 0x100c) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x20985b (0x0#16) wr
    (mov_m16_imm16_rex_effect_step_data 0x209850 0x41 (by decide) (.sib 13 (some 2) 0 (.d32 0x100c)) (by decide) rfl rfl 0x0)
    (mov_m16_imm16_rex_effect_exact_data 0x209850 0x41 (by decide) (.sib 13 (some 2) 0 (.d32 0x100c)) (by decide) rfl rfl 0x0)
    ⟨h.pc,wr.valid root⟩ code209850.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp)
  rw [eq] at st
  exact written o h.covered st low

theorem op20985b (o : Ordinary r) (h : Reached r k root 0x20985b)
    {v : BitVec 16} (eq : 0x62a9ea = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x209862 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9ea) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9ea) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209862
    (movzx_r32_m16_effect_step_data 0x20985b 1 (.rip 0x421188) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x20985b 1 (.rip 0x421188) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code20985b.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209862 (o : Ordinary r) (h : Reached r k root 0x209862) :
    Keep r k root 0x209868 ∧
    cc (stage r (k+1)) 4 = decide ((R r k 1).setWidth 32 &&& 0x100 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209868
    (test_r32_imm32_effect_step 0x209862 0xc1 0x100 rfl rfl)
    (test_r32_imm32_effect_exact 0x209862 0xc1 0x100 rfl rfl)
    h.pc code209862.slice rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 1).setWidth 32 &&& 0x100) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op209868 (o : Ordinary r) (h : Reached r k root 0x209868) :
    Put r k root 0x20986c 6 (mergeGPR 8 (if cc (stage r k) 4 then 1 else 0) (R r k 6)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20986c
    (setcc_r8_rex_effect_step 0x209868 4 0x40 (by decide) 0xc6 rfl (cc (stage r k) 4))
    (setcc_r8_rex_effect_exact 0x209868 4 0x40 (by decide) 0xc6 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ code209868.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20986c (o : Ordinary r) (h : Reached r k root 0x20986c) :
    Put r k root 0x209870 6 (mergeGPR 8 ((R r k 6).setWidth 8 ||| 0x3c) (R r k 6)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209870
    (or_r8_imm8_rex_effect_step 0x20986c 0x40 0xce 0x3c (by decide) rfl rfl)
    (or_r8_imm8_rex_effect_exact 0x20986c 0x40 0xce 0x3c (by decide) rfl rfl)
    h.pc code20986c.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op209870 (o : Ordinary r) (h : Reached r k root 0x209870)
    (eq : R r k 13 + (R r k 2 <<< 0) + 0x1003 = a) (wr0 : Writable (M r k) a 1) :
    Written r k root 0x209878 a ((R r k 6).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (R r k 13 + (R r k 2 <<< 0) + 0x1003) 1 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209878 ((R r k 6).setWidth 8) wr
    (mov_m8_r8_rex_effect_step_data 0x209870 0x41 (by decide) 6 (.sib 13 (some 2) 0 (.d32 0x1003)) (by decide) rfl rfl)
    (mov_m8_r8_rex_effect_exact_data 0x209870 0x41 (by decide) 6 (.sib 13 (some 2) 0 (.d32 0x1003)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code209870.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209878 (o : Ordinary r) (h : Reached r k root 0x209878) :
    Put r k root 0x20987a 1 (((R r k 1).setWidth 32 + 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20987a
    (inc_r32_effect_step 0x209878 0xc1 rfl rfl)
    (inc_r32_effect_exact 0x209878 0xc1 rfl rfl)
    h.pc code209878.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20987a (o : Ordinary r) (h : Reached r k root 0x20987a)
    (eq : 0x62a9ea = a) (wr0 : Writable (M r k) a 2) :
    Written r k root 0x209881 a ((R r k 1).setWidth 16) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (0x62a9ea) 2 := by
    rw [eq,stage_ram]; exact wr0
  have low := wr0.limit
  obtain ⟨t,st⟩ := store h 0x209881 ((R r k 1).setWidth 16) wr
    (mov_m16_r16_effect_step_data 0x20987a 1 (.rip 0x421169) (by decide) rfl rfl)
    (mov_m16_r16_effect_exact_data 0x20987a 1 (.rip 0x421169) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ code20987a.slice (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect])
  rw [eq] at st
  exact written o h.covered st low

theorem op209881 (o : Ordinary r) (h : Reached r k root 0x209881)
    {v : BitVec 16} (eq : 0x62a9ea = a) (rd0 : Backed (M r k) a 2) (dataEq : D r k a 16 = v) :
    Put r k root 0x209888 1 (v.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a9ea) 2 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a9ea) 16 = v := by
    rw [Backed.load (n := 16) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x209888
    (movzx_r32_m16_effect_step_data 0x209881 1 (.rip 0x421162) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data 0x209881 1 (.rip 0x421162) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code209881.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op209888 (o : Ordinary r) (h : Reached r k root 0x209888) :
    Put r k root 0x20988d 2 (0xa8001044) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20988d
    (mov_r32_imm32_effect_step 0x209888 0xba (by unfold MovImmOpcode; decide) 0xa8001044)
    (mov_r32_imm32_effect_exact 0x209888 0xba (by unfold MovImmOpcode; decide) 0xa8001044)
    h.pc code209888.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20988d (o : Ordinary r) (h : Reached r k root 0x20988d)
    (eq : R r k 2 + 0 = a) (bar : Bar a) (map : BarMap r k a) :
    Written r k root 0x20988f a ((R r k 1).setWidth 32) :=
  ringBar o h (.base 2 .none) (by decide) rfl rfl 1 code20988d.slice eq bar map

theorem op20988f (o : Ordinary r) (h : Reached r k root 0x20988f) :
    Put r k root 0x209893 4 (R r k 4 + 0x18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x209893
    (add_r64_imm8_effect_step 0x20988f 0x48 0xc4 0x18 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x20988f 0x48 0xc4 0x18 (by decide) rfl rfl)
    h.pc code20988f.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op209893 (o : Ordinary r) (h : Reached r k root 0x209893)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209894 sp 3 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5b (by unfold PopOpcode; decide) (by decide) code209893.slice

theorem op209894 (o : Ordinary r) (h : Reached r k root 0x209894)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209896 sp 12 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5c (by unfold PopOpcode; decide) (by decide) code209894.slice

theorem op209896 (o : Ordinary r) (h : Reached r k root 0x209896)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x209898 sp 13 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code209896.slice

theorem op209898 (o : Ordinary r) (h : Reached r k root 0x209898)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20989a sp 14 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5e (by unfold PopOpcode; decide) (by decide) code209898.slice

theorem op20989a (o : Ordinary r) (h : Reached r k root 0x20989a)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20989c sp 15 w ∧ Trace r k (k+1) noneAt :=
  NicSys.popHi o h pos v 0x5f (by unfold PopOpcode; decide) (by decide) code20989a.slice

theorem op20989c (o : Ordinary r) (h : Reached r k root 0x20989c)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x20989d sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code20989c.slice

theorem op20989d (o : Ordinary r) (h : Reached r k root 0x20989d)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code20989d.slice

end JobChannel.HTTPS.Agent.Low.NicSys
