import Harness.Proofs.SchedFirstOps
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
theorem op201f31 (o : Ordinary r) (h : Here r k root 0x201f31) :
    Put r k root 0x201f34 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f34
    (mov_r64_r64_effect_step 0x201f31 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x201f31 0x48 0xe5 (by decide) rfl)
    h.dest.pc bytes201f31 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op201f3b (o : Ordinary r) (h : Here r k root 0x201f3b) :
    Put r k root 0x201f3e 3 (R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f3e
    (mov_r64_r64_effect_step 0x201f3b 0x48 0xfb (by decide) rfl)
    (mov_r64_r64_effect_exact 0x201f3b 0x48 0xfb (by decide) rfl)
    h.dest.pc bytes201f3b rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op201f43 (o : Ordinary r) (h : Here r k root 0x201f43) :
    Put r k root 0x201f46 14 (zext (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f46
    (mov_r32_r32_rex_effect_step 0x201f43 0x41 0xc6 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x201f43 0x41 0xc6 (by decide) rfl)
    h.dest.pc bytes201f43 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op201f46 (o : Ordinary r) (h : Here r k root 0x201f46) :
    Cmp r k root 0x201f49 (decide ((R r k 0).setWidth 32 = 0xffffffff)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f49
    (cmp_r32_imm8_effect_step 0x201f46 0xf8 0xff rfl rfl)
    (cmp_r32_imm8_effect_exact 0x201f46 0xf8 0xff rfl rfl)
    h.dest.pc bytes201f46 rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 0).setWidth 32 = 0xffffffff)
  exact cmpBit (x := (R r k 0).setWidth 32) (y := 0xffffffff) e.flags

theorem op201f49 (o : Ordinary r) (h : Here r k root 0x201f49) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x201f4b else 0x201f53) := by
  have step := cond8 o h.dest 5 0x8 (!z) (by rw [neBit,hz]) bytes201f49 (by decide)
  cases z <;> exact keep h.bank step

theorem op201f50 (o : Ordinary r) (h : Here r k root 0x201f50) :
    Put r k root 0x201f53 14 (zext (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f53
    (mov_r32_r32_rex_effect_step 0x201f50 0x41 0xc6 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x201f50 0x41 0xc6 (by decide) rfl)
    h.dest.pc bytes201f50 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op201f53 (o : Ordinary r) (h : Here r k root 0x201f53) :
    Put r k root 0x201f56 0 (zext (R r k 14)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f56
    (mov_r32_r32_rex_effect_step 0x201f53 0x44 0xf0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x201f53 0x44 0xf0 (by decide) rfl)
    h.dest.pc bytes201f53 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op201f56 (o : Ordinary r) (h : Here r k root 0x201f56) :
    Put r k root 0x201f5d 12 (scaled (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f5d
    (imul_r64_r64_imm32_effect_step 0x201f56 0x4c (by decide) 0xe0 rfl 0x390)
    (imul_r64_r64_imm32_effect_exact 0x201f56 0x4c (by decide) 0xe0 rfl 0x390)
    h.dest.pc bytes201f56 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem op201f5d (o : Ordinary r) (h : Here r k root 0x201f5d) :
    Put r k root 0x201f63 0 ((D r k 0x20d1f8 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0xb295)
  have eq : am.addr (stage r k) 0x201f63 = 0x20d1f8 := rfl
  have wr := h.bank.wr (a := 0x20d1f8) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x201f63) 32 = D r k 0x20d1f8 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f63
    (mov_r32_m32_low_effect_step_data 0x201f5d 0 am (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x201f5d 0 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes201f5d) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op201f63 (o : Ordinary r) (h : Here r k root 0x201f63) :
    Cmp r k root 0x201f66 (decide ((R r k 0).setWidth 32 = (R r k 14).setWidth 32)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f66
    (cmp_r32_r32_rex_effect_step 0x201f63 0x44 0xf0 (by decide) rfl)
    (cmp_r32_r32_rex_effect_exact 0x201f63 0x44 0xf0 (by decide) rfl)
    h.dest.pc bytes201f63 rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 0).setWidth 32 = (R r k 14).setWidth 32)
  exact cmpBit (x := (R r k 0).setWidth 32) (y := (R r k 14).setWidth 32) e.flags

theorem op201f66 (o : Ordinary r) (h : Here r k root 0x201f66) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x201f97 else 0x201f68) := by
  have step := cond8 o h.dest 4 0x2f z hz bytes201f66 (by decide)
  cases z <;> exact keep h.bank step

theorem op201f68 (o : Ordinary r) (h : Here r k root 0x201f68) :
    Put r k root 0x201f70 15 (R r k 12 + 0x20d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f70
    (lea_r64_effect_step 0x201f68 0x4d (by decide) 7 (.sib 12 none 0 (.d32 0x20d210)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x201f68 0x4d (by decide) 7 (.sib 12 none 0 (.d32 0x20d210)) (by decide) rfl rfl)
    h.dest.pc bytes201f68 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op201f70 (o : Ordinary r) (h : Here r k root 0x201f70) :
    Cmp r k root 0x201f73 (decide ((R r k 0).setWidth 32 = 0xffffffff)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f73
    (cmp_r32_imm8_effect_step 0x201f70 0xf8 0xff rfl rfl)
    (cmp_r32_imm8_effect_exact 0x201f70 0xf8 0xff rfl rfl)
    h.dest.pc bytes201f70 rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 0).setWidth 32 = 0xffffffff)
  exact cmpBit (x := (R r k 0).setWidth 32) (y := 0xffffffff) e.flags

theorem op201f73 (o : Ordinary r) (h : Here r k root 0x201f73) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x201f88 else 0x201f75) := by
  have step := cond8 o h.dest 4 0x13 z hz bytes201f73 (by decide)
  cases z <;> exact keep h.bank step

theorem op201f75 (o : Ordinary r) (h : Here r k root 0x201f75) :
    Put r k root 0x201f7c 0 (scaled (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f7c
    (imul_r64_r64_imm32_effect_step 0x201f75 0x48 (by decide) 0xc0 rfl 0x390)
    (imul_r64_r64_imm32_effect_exact 0x201f75 0x48 (by decide) 0xc0 rfl 0x390)
    h.dest.pc bytes201f75 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op201f7c (o : Ordinary r) (h : Here r k root 0x201f7c) :
    Put r k root 0x201f83 7 (R r k 0 + 0x20d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f83
    (lea_r64_effect_step 0x201f7c 0x48 (by decide) 7 (.base 0 (.d32 0x20d210)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x201f7c 0x48 (by decide) 7 (.base 0 (.d32 0x20d210)) (by decide) rfl rfl)
    h.dest.pc bytes201f7c rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op201f88 (o : Ordinary r) (h : Here r k root 0x201f88) :
    Put r k root 0x201f8b 7 (R r k 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f8b
    (mov_r64_r64_effect_step 0x201f88 0x4c 0xff (by decide) rfl)
    (mov_r64_r64_effect_exact 0x201f88 0x4c 0xff (by decide) rfl)
    h.dest.pc bytes201f88 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op201f90 (o : Ordinary r) (h : Here r k root 0x201f90) :
    Write r k root 0x201f97 0x20d1f8 ((R r k 14).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0xb261)
  have eq : am.addr (stage r k) 0x201f97 = 0x20d1f8 := rfl
  have wr := h.bank.wr (a := 0x20d1f8) (n := 4) (by unfold loc; decide)
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x201f97 0x20d1f8 ((R r k 14).setWidth 32) := by
    change ∃ t, Store root (stage r k) t _ (am.addr (stage r k) 0x201f97) _
    exact store h.dest 0x201f97 ((R r k 14).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x201f90 0x44 (by decide) 6 am (by decide) rfl rfl)
      (mov_m32_r32_effect_exact_data 0x201f90 0x44 (by decide) 6 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes201f90) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by decide) (by decide) (by decide)

theorem op201f97 (o : Ordinary r) (h : Here r k root 0x201f97) :
    Cmp r k root 0x201f9e (decide (D r k 0x20d1f0 32 = (R r k 14).setWidth 32)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0xb252)
  have eq : am.addr (stage r k) 0x201f9e = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x201f9e) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f9e
    (cmp_m32_r32_rex_effect_step_data 0x201f97 0x44 (by decide) 6 am (by decide) rfl rfl)
    (cmp_m32_r32_rex_effect_exact_data 0x201f97 0x44 (by decide) 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes201f97) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k 0x20d1f0 32 = (R r k 14).setWidth 32)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x201f9e) 32) (y := (R r k 14).setWidth 32) e.flags

theorem op201f9e (o : Ordinary r) (h : Here r k root 0x201f9e) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x201fc1 else 0x201fa0) := by
  have step := cond8 o h.dest 4 0x21 z hz bytes201f9e (by decide)
  cases z <;> exact keep h.bank step

theorem op201fa0 (o : Ordinary r) (h : Here r k root 0x201fa0)
    (addr : R r k 12 + 0x20d4e8 = a) (ok : loc a 8) :
    Put r k root 0x201fa8 7 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.sib 12 none 0 (.d32 0x20d4e8))
  have eq : am.addr (stage r k) 0x201fa8 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x201fa8) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fa8
    (mov_r64_m64_effect_step_data 0x201fa0 0x49 (by decide) 7 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x201fa0 0x49 (by decide) 7 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes201fa0) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op201fad (o : Ordinary r) (h : Here r k root 0x201fad)
    (addr : R r k 12 + 0x20d4f0 = a) (ok : loc a 8) :
    Put r k root 0x201fb5 7 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.sib 12 none 0 (.d32 0x20d4f0))
  have eq : am.addr (stage r k) 0x201fb5 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x201fb5) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fb5
    (mov_r64_m64_effect_step_data 0x201fad 0x49 (by decide) 7 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x201fad 0x49 (by decide) 7 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes201fad) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op201fba (o : Ordinary r) (h : Here r k root 0x201fba) :
    Write r k root 0x201fc1 0x20d1f0 ((R r k 14).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0xb22f)
  have eq : am.addr (stage r k) 0x201fc1 = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x201fc1 0x20d1f0 ((R r k 14).setWidth 32) := by
    change ∃ t, Store root (stage r k) t _ (am.addr (stage r k) 0x201fc1) _
    exact store h.dest 0x201fc1 ((R r k 14).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x201fba 0x44 (by decide) 6 am (by decide) rfl rfl)
      (mov_m32_r32_effect_exact_data 0x201fba 0x44 (by decide) 6 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes201fba) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by decide) (by decide) (by decide)

theorem op201fc1 (o : Ordinary r) (h : Here r k root 0x201fc1) :
    Put r k root 0x201fc9 0 (R r k 12 + 0x20d410) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fc9
    (lea_r64_effect_step 0x201fc1 0x49 (by decide) 0 (.sib 12 none 0 (.d32 0x20d410)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x201fc1 0x49 (by decide) 0 (.sib 12 none 0 (.d32 0x20d410)) (by decide) rfl rfl)
    h.dest.pc bytes201fc1 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op201fc9 (o : Ordinary r) (h : Here r k root 0x201fc9) :
    Put r k root 0x201fcb 1 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fcb
    (xor_r32_r32_effect_step 0x201fc9 0xc9 rfl)
    (xor_r32_r32_effect_exact 0x201fc9 0xc9 rfl)
    h.dest.pc bytes201fc9 rfl rfl
  have zero : reg t 1 = ((R r k 1).setWidth 32 ^^^ (R r k 1).setWidth 32).setWidth 64 := e.writes
  rw [BitVec.xor_self] at zero
  refine put h.bank (Fetched.change edge o zero ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op201fcb (o : Ordinary r) (h : Here r k root 0x201fcb) :
    Keep r k root 0x201fd0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fd0
    (nop_m_effect_step 0x201fcb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x201fcb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    h.dest.pc bytes201fcb rfl rfl
  exact keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

theorem op201fd0 (o : Ordinary r) (h : Here r k root 0x201fd0)
    (addr : R r k 0 + (R r k 1 <<< 3) + 0 = a) (ok : loc a 8) :
    Put r k root 0x201fd4 2 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.sib 0 (some 1) 3 .none)
  have eq : am.addr (stage r k) 0x201fd4 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x201fd4) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fd4
    (mov_r64_m64_effect_step_data 0x201fd0 0x48 (by decide) 2 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x201fd0 0x48 (by decide) 2 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes201fd0) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op201fd4 (o : Ordinary r) (h : Here r k root 0x201fd4)
    (addr : R r k 3 + (R r k 1 <<< 3) + 0 = a) (ok : loc a 8) :
    Write r k root 0x201fd8 a (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.sib 3 (some 1) 3 .none)
  have eq : am.addr (stage r k) 0x201fd8 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x201fd8 a (R r k 2) := by
    rw [←eq]
    exact store h.dest 0x201fd8 (R r k 2) wr
      (mov_m64_r64_effect_step_data 0x201fd4 0x48 (by decide) 2 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x201fd4 0x48 (by decide) 2 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes201fd4) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem op201fd8 (o : Ordinary r) (h : Here r k root 0x201fd8) :
    Put r k root 0x201fdb 1 (R r k 1 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fdb
    (inc_r64_effect_step 0x201fd8 0x48 0xc1 (by decide) rfl rfl)
    (inc_r64_effect_exact 0x201fd8 0x48 0xc1 (by decide) rfl rfl)
    h.dest.pc bytes201fd8 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op201fdb (o : Ordinary r) (h : Here r k root 0x201fdb) :
    Cmp r k root 0x201fdf (decide (R r k 1 = 0x16)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fdf
    (cmp_r64_imm8_effect_step 0x201fdb 0x48 0xf9 0x16 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x201fdb 0x48 0xf9 0x16 (by decide) rfl rfl)
    h.dest.pc bytes201fdb rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (R r k 1 = 0x16)
  exact cmpBit (x := R r k 1) (y := 0x16) e.flags

theorem op201fdf (o : Ordinary r) (h : Here r k root 0x201fdf) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x201fe1 else 0x201fd0) := by
  have step := cond8 o h.dest 5 0xef (!z) (by rw [neBit,hz]) bytes201fdf (by decide)
  cases z <;> exact keep h.bank step

theorem op201fe1 (o : Ordinary r) (h : Here r k root 0x201fe1)
    (addr : R r k 12 + 0x20d4dc = a) (ok : loc a 4) :
    Put r k root 0x201fe9 0 ((D r k a 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.sib 12 none 0 (.d32 0x20d4dc))
  have eq : am.addr (stage r k) 0x201fe9 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x201fe9) 32 = D r k a 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201fe9
    (mov_r32_m32_effect_step_data 0x201fe1 0x41 (by decide) 0 am (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x201fe1 0x41 (by decide) 0 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes201fe1) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op201fe9 (o : Ordinary r) (h : Here r k root 0x201fe9)
    (addr : R r k 12 + 0x20d4dc = a) (ok : loc a 4) :
    Write r k root 0x201ff5 a (0#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.sib 12 none 0 (.d32 0x20d4dc))
  have eq : am.addr (stage r k) 0x201ff5 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x201ff5 a (0#32) := by
    rw [←eq]
    exact store h.dest 0x201ff5 (0#32) wr
      (mov_m32_imm32_rex_effect_step_data 0x201fe9 0x41 (by decide) am (by decide) rfl rfl 0)
      (mov_m32_imm32_rex_effect_exact_data 0x201fe9 0x41 (by decide) am (by decide) rfl rfl 0)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes201fe9) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp [movM32Imm32Effect])
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

end Sched
end JobChannel.HTTPS.Agent.Low
