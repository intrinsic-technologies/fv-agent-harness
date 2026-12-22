import Harness.Proofs.SchedBytes
import Harness.Proofs.SchedBase
import Harness.Proofs.PipeDescriptorSteps
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
set_option autoImplicit false
set_option maxHeartbeats 1400000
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
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
open X86Proofs.VM

structure Cmp (r : KernelRun) (k : Nat) (root q : Word) (z : Bool) : Prop
    extends Keep r k root q where
  zero : Z r (k+1) = z

structure PreserveZ (r : KernelRun) (k : Nat) (root q : Word) (j : BitVec 5) (val : Word) : Prop
    extends Put r k root q j val where
  zero : Z r (k+1) = Z r k

def scaled (x : Word) := BitVec.ofInt 64 (x.toInt * ((0x390#32).signExtend 64).toInt)
def zext (x : Word) := (x.setWidth 32).setWidth 64
def flagByte (b : Bool) : BitVec 8 := if b then 1 else 0

theorem cmpBit {x y : BitVec n} {s : Cpu}
    (e : (StatusFlagsOutcome.ofStatusFlags (cmpSpec x y)).Allows (flags s)) :
    cc s 4 = decide (x = y) := by
  rw [cc,exactFlags e,condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem neBit : cc (stage r k) 5 = !Z r k := by
  rw [Z,cc,cc,condHolds_4,condHolds_5]

theorem op208511 (o : Ordinary r) (h : Here r k root 0x208511) :
    Put r k root 0x208514 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208514
    (mov_r64_r64_effect_step 0x208511 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x208511 0x48 0xe5 (by decide) rfl)
    h.dest.pc bytes208511 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op20851d (o : Ordinary r) (h : Here r k root 0x20851d) :
    Put r k root 0x208521 4 (R r k 4 - 24) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208521
    (sub_r64_imm8_effect_step 0x20851d 0x48 0xec 0x18 (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact 0x20851d 0x48 0xec 0x18 (by decide) rfl rfl)
    h.dest.pc bytes20851d rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op208521 (o : Ordinary r) (h : Here r k root 0x208521) :
    Put r k root 0x208527 6 ((D r k 0x20d1f0 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0x4cc9)
  have eq : am.addr (stage r k) 0x208527 = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x208527) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208527
    (mov_r32_m32_low_effect_step_data 0x208521 6 am (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x208521 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes208521) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op208527 (o : Ordinary r) (h : Here r k root 0x208527) :
    Put r k root 0x208529 6 (((R r k 6).setWidth 32 + 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208529
    (inc_r32_effect_step 0x208527 0xc6 rfl rfl)
    (inc_r32_effect_exact 0x208527 0xc6 rfl rfl)
    h.dest.pc bytes208527 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op208529 (o : Ordinary r) (h : Here r k root 0x208529) :
    Put r k root 0x20852c 12 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20852c
    (xor_r32_r32_rex_effect_step 0x208529 0x45 0xe4 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x208529 0x45 0xe4 (by decide) rfl)
    h.dest.pc bytes208529 rfl rfl
  have zero : reg t 12 = ((R r k 12).setWidth 32 ^^^ (R r k 12).setWidth 32).setWidth 64 := e.writes
  rw [BitVec.xor_self] at zero
  refine put h.bank (Fetched.change edge o zero ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem op20852c (o : Ordinary r) (h : Here r k root 0x20852c)
    (addr : R r k 5 + 0xffffffffffffffd0 = a) (ok : loc a 8) :
    Write r k root 0x208530 a (R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xd0))
  have eq : am.addr (stage r k) 0x208530 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x208530 a (R r k 6) := by
    rw [←eq]
    exact store h.dest 0x208530 (R r k 6) wr
      (mov_m64_r64_effect_step_data 0x20852c 0x48 (by decide) 6 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x20852c 0x48 (by decide) 6 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes20852c) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem op208530 (o : Ordinary r) (h : Here r k root 0x208530) :
    Put r k root 0x208534 13 (zext (R r k 6 + (R r k 12 <<< 0) + 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208534
    (lea_r32_rex_effect_step 0x208530 0x46 (by decide) 5 (.sib 6 (some 12) 0 .none) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x208530 0x46 (by decide) 5 (.sib 6 (some 12) 0 .none) (by decide) rfl rfl)
    h.dest.pc bytes208530 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op208534 (o : Ordinary r) (h : Here r k root 0x208534) :
    Put r k root 0x208538 13 (((R r k 13).setWidth 32 &&& 15).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208538
    (and_r32_imm8_rex_effect_step 0x208534 0x41 0xe5 0xf (by decide) rfl rfl)
    (and_r32_imm8_rex_effect_exact 0x208534 0x41 0xe5 0xf (by decide) rfl rfl)
    h.dest.pc bytes208534 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem op208538 (o : Ordinary r) (h : Here r k root 0x208538) :
    Put r k root 0x20853f 14 (scaled (R r k 13)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20853f
    (imul_r64_r64_imm32_effect_step 0x208538 0x4d (by decide) 0xf5 rfl 0x390)
    (imul_r64_r64_imm32_effect_exact 0x208538 0x4d (by decide) 0xf5 rfl 0x390)
    h.dest.pc bytes208538 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem op20853f (o : Ordinary r) (h : Here r k root 0x20853f) :
    Put r k root 0x208546 2 (R r k 14 + 0x20d4c0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208546
    (lea_r64_effect_step 0x20853f 0x49 (by decide) 2 (.base 14 (.d32 0x20d4c0)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20853f 0x49 (by decide) 2 (.base 14 (.d32 0x20d4c0)) (by decide) rfl rfl)
    h.dest.pc bytes20853f rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op208546 (o : Ordinary r) (h : Here r k root 0x208546)
    (addr : R r k 14 + 0x20d4c0 = a) (ok : loc a 4) :
    Cmp r k root 0x20854e (decide (D r k a 32 = 2)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 14 (.d32 0x20d4c0))
  have eq : am.addr (stage r k) 0x20854e = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x20854e) 32 = D r k a 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20854e
    (cmp_m32_imm8_rex_effect_step_data 0x208546 0x41 (by decide) am (by decide) rfl rfl 2)
    (cmp_m32_imm8_rex_effect_exact_data 0x208546 0x41 (by decide) am (by decide) rfl rfl 2)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes208546) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k a 32 = 2)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x20854e) 32) (y := 2) e.flags

theorem op20854e (o : Ordinary r) (h : Here r k root 0x20854e) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x208554 else 0x2085f0) := by
  have step := cond32 o h.dest 5 0x9c (!z) (by rw [neBit,hz]) bytes20854e (by decide)
  cases z <;> exact keep h.bank step

theorem op208554 (o : Ordinary r) (h : Here r k root 0x208554)
    (addr : R r k 5 + 0xffffffffffffffc8 = a) (ok : loc a 8) :
    Write r k root 0x208558 a (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xc8))
  have eq : am.addr (stage r k) 0x208558 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x208558 a (R r k 2) := by
    rw [←eq]
    exact store h.dest 0x208558 (R r k 2) wr
      (mov_m64_r64_effect_step_data 0x208554 0x48 (by decide) 2 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x208554 0x48 (by decide) 2 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes208554) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem op208558 (o : Ordinary r) (h : Here r k root 0x208558) :
    Cmp r k root 0x20855b (decide (R r k 13 = 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20855b
    (test_r64_r64_effect_step 0x208558 0x4d 0xed (by decide) rfl)
    (test_r64_r64_effect_exact 0x208558 0x4d 0xed (by decide) rfl)
    h.dest.pc bytes208558 rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (R r k 13 = 0)
  have zero : (flags t).ZF = ((R r k 13 &&& R r k 13) == 0) := e.flags.2.2.2.1
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20855b (o : Ordinary r) (h : Here r k root 0x20855b) :
    Put r k root 0x20855e 0 (mergeGPR 8 (flagByte (Z r k)) (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20855e
    (setcc_r8_effect_step 0x20855b 4 0xc0 rfl (by decide) (Z r k))
    (setcc_r8_effect_exact 0x20855b 4 0xc0 rfl (by decide) (Z r k))
    ⟨h.dest.pc,rfl⟩ bytes20855b rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20855e (o : Ordinary r) (h : Here r k root 0x20855e) :
    Cmp r k root 0x208565 (decide (D r k 0x20d1f0 32 = 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0x4c8b)
  have eq : am.addr (stage r k) 0x208565 = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x208565) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208565
    (cmp_m32_imm8_effect_step_data 0x20855e am (by decide) rfl rfl 0)
    (cmp_m32_imm8_effect_exact_data 0x20855e am (by decide) rfl rfl 0)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes20855e) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k 0x20d1f0 32 = 0)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x208565) 32) (y := 0) e.flags

theorem op208565 (o : Ordinary r) (h : Here r k root 0x208565) :
    Put r k root 0x208569 15 (mergeGPR 8 (flagByte (!Z r k)) (R r k 15)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208569
    (setcc_r8_rex_effect_step 0x208565 5 0x41 (by decide) 0xc7 rfl (!Z r k))
    (setcc_r8_rex_effect_exact 0x208565 5 0x41 (by decide) 0xc7 rfl (!Z r k))
    ⟨h.dest.pc,neBit⟩ bytes208565 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op208569 (o : Ordinary r) (h : Here r k root 0x208569) :
    Put r k root 0x20856c 15 (mergeGPR 8 ((R r k 15).setWidth 8 &&& (R r k 0).setWidth 8) (R r k 15)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20856c
    (and_r8_r8_rex_effect_step 0x208569 0x41 0xc7 (by decide) rfl)
    (and_r8_r8_rex_effect_exact 0x208569 0x41 0xc7 (by decide) rfl)
    h.dest.pc bytes208569 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem op20856c (o : Ordinary r) (h : Here r k root 0x20856c) :
    Cmp r k root 0x208570 (decide ((R r k 15).setWidth 8 = 0x1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208570
    (cmp_r8_imm8_rex_effect_step 0x20856c 0x41 0xff 0x1 (by decide) rfl rfl)
    (cmp_r8_imm8_rex_effect_exact 0x20856c 0x41 0xff 0x1 (by decide) rfl rfl)
    h.dest.pc bytes20856c rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 15).setWidth 8 = 0x1)
  exact cmpBit (x := (R r k 15).setWidth 8) (y := 0x1) e.flags

theorem op208570 (o : Ordinary r) (h : Here r k root 0x208570) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x208572 else 0x20857e) := by
  have step := cond8 o h.dest 5 0xc (!z) (by rw [neBit,hz]) bytes208570 (by decide)
  cases z <;> exact keep h.bank step

theorem op208572 (o : Ordinary r) (h : Here r k root 0x208572)
    (addr : (0x20d4e8 : Word) = a) (ok : loc a 8) :
    Put r k root 0x208579 7 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0x4f6f)
  have eq : am.addr (stage r k) 0x208579 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x208579) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208579
    (mov_r64_m64_effect_step_data 0x208572 0x48 (by decide) 7 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x208572 0x48 (by decide) 7 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes208572) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op20857e (o : Ordinary r) (h : Here r k root 0x20857e) :
    Put r k root 0x208585 7 (R r k 14 + 0x20d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208585
    (lea_r64_effect_step 0x20857e 0x49 (by decide) 7 (.base 14 (.d32 0x20d210)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20857e 0x49 (by decide) 7 (.base 14 (.d32 0x20d210)) (by decide) rfl rfl)
    h.dest.pc bytes20857e rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

end Sched
end JobChannel.HTTPS.Agent.Low
