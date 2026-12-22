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
theorem op20858a (o : Ordinary r) (h : Here r k root 0x20858a) :
    Cmp r k root 0x20858d (decide ((R r k 15).setWidth 8 = 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20858d
    (test_r8_r8_rex_effect_step 0x20858a 0x45 0xff (by decide) rfl)
    (test_r8_r8_rex_effect_exact 0x20858a 0x45 0xff (by decide) rfl)
    h.dest.pc bytes20858a rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 15).setWidth 8 = 0)
  have zero : (flags t).ZF = (((R r k 15).setWidth 8 &&& (R r k 15).setWidth 8) == 0) := e.flags.2.2.2.1
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20858d (o : Ordinary r) (h : Here r k root 0x20858d) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x2085c2 else 0x20858f) := by
  have step := cond8 o h.dest 4 0x33 z hz bytes20858d (by decide)
  cases z <;> exact keep h.bank step

theorem op20858f (o : Ordinary r) (h : Here r k root 0x20858f) :
    Put r k root 0x208595 6 ((D r k 0x20d1f0 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0x4c5b)
  have eq : am.addr (stage r k) 0x208595 = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x208595) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208595
    (mov_r32_m32_low_effect_step_data 0x20858f 6 am (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x20858f 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes20858f) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op208595 (o : Ordinary r) (h : Here r k root 0x208595) :
    Put r k root 0x20859c 1 (scaled (R r k 6)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20859c
    (imul_r64_r64_imm32_effect_step 0x208595 0x48 (by decide) 0xce rfl 0x390)
    (imul_r64_r64_imm32_effect_exact 0x208595 0x48 (by decide) 0xce rfl 0x390)
    h.dest.pc bytes208595 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op20859c (o : Ordinary r) (h : Here r k root 0x20859c) :
    Put r k root 0x2085a1 2 (0xffffffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085a1
    (mov_r32_imm32_effect_step 0x20859c 0xba (by unfold MovImmOpcode; decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x20859c 0xba (by unfold MovImmOpcode; decide) 0xffffffff)
    h.dest.pc bytes20859c rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op2085a1 (o : Ordinary r) (h : Here r k root 0x2085a1) :
    Cmp r k root 0x2085a4 (decide (R r k 6 = R r k 2)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085a4
    (cmp_r64_r64_effect_step 0x2085a1 0x48 0xd6 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x2085a1 0x48 0xd6 (by decide) rfl)
    h.dest.pc bytes2085a1 rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (R r k 6 = R r k 2)
  exact cmpBit (x := R r k 6) (y := R r k 2) e.flags

theorem op2085a4 (o : Ordinary r) (h : Here r k root 0x2085a4) :
    PreserveZ r k root 0x2085ab 2 (R r k 1 + 0x20d4e8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085ab
    (lea_r64_effect_step 0x2085a4 0x48 (by decide) 2 (.base 1 (.d32 0x20d4e8)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x2085a4 0x48 (by decide) 2 (.base 1 (.d32 0x20d4e8)) (by decide) rfl rfl)
    h.dest.pc bytes2085a4 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · unfold Z
    rw [(Fetched.result edge o).next o]
    change cc t 4 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2085ab (o : Ordinary r) (h : Here r k root 0x2085ab) :
    PreserveZ r k root 0x2085b0 1 (0x20d010) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085b0
    (mov_r32_imm32_effect_step 0x2085ab 0xb9 (by unfold MovImmOpcode; decide) 0x20d010)
    (mov_r32_imm32_effect_exact 0x2085ab 0xb9 (by unfold MovImmOpcode; decide) 0x20d010)
    h.dest.pc bytes2085ab rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · unfold Z
    rw [(Fetched.result edge o).next o]
    change cc t 4 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2085b0 (o : Ordinary r) (h : Here r k root 0x2085b0) :
    Put r k root 0x2085b4 2 (if Z r k then R r k 1 else R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085b4
    (cmov_r64_r64_effect_step 0x2085b0 4 0x48 (by decide) 0xd1 rfl (Z r k))
    (cmov_r64_r64_effect_exact 0x2085b0 4 0x48 (by decide) 0xd1 rfl (Z r k))
    ⟨h.dest.pc,rfl⟩ bytes2085b0 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op2085b4 (o : Ordinary r) (h : Here r k root 0x2085b4)
    (addr : R r k 2 + 0 = a) (ok : loc a 8) :
    Put r k root 0x2085b7 7 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 2 .none)
  have eq : am.addr (stage r k) 0x2085b7 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2085b7) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085b7
    (mov_r64_m64_effect_step_data 0x2085b4 0x48 (by decide) 7 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2085b4 0x48 (by decide) 7 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2085b4) rfl rfl
  refine put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op2085b7 (o : Ordinary r) (h : Here r k root 0x2085b7) :
    Put r k root 0x2085ba 15 (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085ba
    (mov_r64_r64_effect_step 0x2085b7 0x49 0xc7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2085b7 0x49 0xc7 (by decide) rfl)
    h.dest.pc bytes2085b7 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op2085bf (o : Ordinary r) (h : Here r k root 0x2085bf) :
    Put r k root 0x2085c2 0 (R r k 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085c2
    (mov_r64_r64_effect_step 0x2085bf 0x4c 0xf8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2085bf 0x4c 0xf8 (by decide) rfl)
    h.dest.pc bytes2085bf rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2085c2 (o : Ordinary r) (h : Here r k root 0x2085c2)
    (addr : R r k 14 + 0x20d4c0 = a) (ok : loc a 4) :
    Cmp r k root 0x2085ca (decide (D r k a 32 = 2)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 14 (.d32 0x20d4c0))
  have eq : am.addr (stage r k) 0x2085ca = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2085ca) 32 = D r k a 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085ca
    (cmp_m32_imm8_rex_effect_step_data 0x2085c2 0x41 (by decide) am (by decide) rfl rfl 2)
    (cmp_m32_imm8_rex_effect_exact_data 0x2085c2 0x41 (by decide) am (by decide) rfl rfl 2)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2085c2) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k a 32 = 2)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x2085ca) 32) (y := 2) e.flags

theorem op2085ca (o : Ordinary r) (h : Here r k root 0x2085ca)
    (addr : R r k 5 + 0xffffffffffffffd0 = a) (ok : loc a 8) :
    PreserveZ r k root 0x2085ce 6 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xd0))
  have eq : am.addr (stage r k) 0x2085ce = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2085ce) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085ce
    (mov_r64_m64_effect_step_data 0x2085ca 0x48 (by decide) 6 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2085ca 0x48 (by decide) 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2085ca) rfl rfl
  refine ⟨put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · unfold Z
    rw [(Fetched.result edge o).next o]
    change cc t 4 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2085ce (o : Ordinary r) (h : Here r k root 0x2085ce)
    (addr : R r k 5 + 0xffffffffffffffc8 = a) (ok : loc a 8) :
    PreserveZ r k root 0x2085d2 2 (D r k a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xc8))
  have eq : am.addr (stage r k) 0x2085d2 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2085d2) 64 = D r k a 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085d2
    (mov_r64_m64_effect_step_data 0x2085ce 0x48 (by decide) 2 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2085ce 0x48 (by decide) 2 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2085ce) rfl rfl
  refine ⟨put h.bank (Fetched.change edge o (by rw [←load]; exact e.writes) ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · unfold Z
    rw [(Fetched.result edge o).next o]
    change cc t 4 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2085d2 (o : Ordinary r) (h : Here r k root 0x2085d2) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x2085d4 else 0x2085f0) := by
  have step := cond8 o h.dest 5 0x1c (!z) (by rw [neBit,hz]) bytes2085d2 (by decide)
  cases z <;> exact keep h.bank step

theorem op2085d4 (o : Ordinary r) (h : Here r k root 0x2085d4) :
    Put r k root 0x2085de 1 (0x4000000000000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085de
    (mov_r64_imm64_effect_step 0x2085d4 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x4000000000000000)
    (mov_r64_imm64_effect_exact 0x2085d4 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x4000000000000000)
    h.dest.pc bytes2085d4 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2085de (o : Ordinary r) (h : Here r k root 0x2085de) :
    Cmp r k root 0x2085e1 (decide (R r k 0 = R r k 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085e1
    (cmp_r64_r64_effect_step 0x2085de 0x48 0xc8 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x2085de 0x48 0xc8 (by decide) rfl)
    h.dest.pc bytes2085de rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (R r k 0 = R r k 1)
  exact cmpBit (x := R r k 0) (y := R r k 1) e.flags

theorem op2085e1 (o : Ordinary r) (h : Here r k root 0x2085e1) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x2085f0 else 0x2085e3) := by
  have step := cond8 o h.dest 4 0xd z hz bytes2085e1 (by decide)
  cases z <;> exact keep h.bank step

theorem op2085e3 (o : Ordinary r) (h : Here r k root 0x2085e3)
    (addr : R r k 14 + 0x20d480 = a) (ok : loc a 8) :
    Write r k root 0x2085ea a (R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 14 (.d32 0x20d480))
  have eq : am.addr (stage r k) 0x2085ea = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x2085ea a (R r k 0) := by
    rw [←eq]
    exact store h.dest 0x2085ea (R r k 0) wr
      (mov_m64_r64_effect_step_data 0x2085e3 0x49 (by decide) 0 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x2085e3 0x49 (by decide) 0 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes2085e3) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem op2085ea (o : Ordinary r) (h : Here r k root 0x2085ea)
    (addr : R r k 2 + 0 = a) (ok : loc a 4) :
    Write r k root 0x2085f0 a (1#32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 2 .none)
  have eq : am.addr (stage r k) 0x2085f0 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x2085f0 a (1#32) := by
    rw [←eq]
    exact store h.dest 0x2085f0 (1#32) wr
      (mov_m32_imm32_effect_step_data 0x2085ea am (by decide) rfl rfl 1)
      (mov_m32_imm32_effect_exact_data 0x2085ea am (by decide) rfl rfl 1)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes2085ea) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp [movM32Imm32Effect])
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem op2085f0 (o : Ordinary r) (h : Here r k root 0x2085f0)
    (addr : R r k 2 + 0 = a) (ok : loc a 4) :
    Cmp r k root 0x2085f3 (decide (D r k a 32 = 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 2 .none)
  have eq : am.addr (stage r k) 0x2085f3 = a := addr
  have wr := h.bank.wr ok
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2085f3) 32 = D r k a 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085f3
    (cmp_m32_imm8_effect_step_data 0x2085f0 am (by decide) rfl rfl 1)
    (cmp_m32_imm8_effect_exact_data 0x2085f0 am (by decide) rfl rfl 1)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2085f0) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k a 32 = 1)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x2085f3) 32) (y := 1) e.flags

theorem op2085f3 (o : Ordinary r) (h : Here r k root 0x2085f3) :
    PreserveZ r k root 0x2085f7 3 ((if Z r k then (R r k 13).setWidth 32 else (R r k 3).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085f7
    (cmov_r32_r32_rex_effect_step 0x2085f3 4 0x41 (by decide) 0xdd rfl (Z r k))
    (cmov_r32_r32_rex_effect_exact 0x2085f3 4 0x41 (by decide) 0xdd rfl (Z r k))
    ⟨h.dest.pc,rfl⟩ bytes2085f3 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl
  · unfold Z
    rw [(Fetched.result edge o).next o]
    change cc t 4 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op2085f7 (o : Ordinary r) (h : Here r k root 0x2085f7) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x20860b else 0x2085f9) := by
  have step := cond8 o h.dest 4 0x12 z hz bytes2085f7 (by decide)
  cases z <;> exact keep h.bank step

theorem op2085f9 (o : Ordinary r) (h : Here r k root 0x2085f9) :
    Put r k root 0x2085fc 12 (((R r k 12).setWidth 32 + 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2085fc
    (inc_r32_rex_effect_step 0x2085f9 0x41 0xc4 (by decide) rfl rfl)
    (inc_r32_rex_effect_exact 0x2085f9 0x41 0xc4 (by decide) rfl rfl)
    h.dest.pc bytes2085f9 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem op2085fc (o : Ordinary r) (h : Here r k root 0x2085fc) :
    Cmp r k root 0x208600 (decide ((R r k 12).setWidth 32 = 0x10)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208600
    (cmp_r32_imm8_rex_effect_step 0x2085fc 0x41 0xfc 0x10 (by decide) rfl rfl)
    (cmp_r32_imm8_rex_effect_exact 0x2085fc 0x41 0xfc 0x10 (by decide) rfl rfl)
    h.dest.pc bytes2085fc rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 12).setWidth 32 = 0x10)
  exact cmpBit (x := (R r k 12).setWidth 32) (y := 0x10) e.flags

theorem op208600 (o : Ordinary r) (h : Here r k root 0x208600) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x208606 else 0x208530) := by
  have step := cond32 o h.dest 5 0xffffff2a (!z) (by rw [neBit,hz]) bytes208600 (by decide)
  cases z <;> exact keep h.bank step

theorem op20860b (o : Ordinary r) (h : Here r k root 0x20860b) :
    Put r k root 0x20860d 0 (zext (R r k 3)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20860d
    (mov_r32_r32_effect_step 0x20860b 0xd8 rfl)
    (mov_r32_r32_effect_exact 0x20860b 0xd8 rfl)
    h.dest.pc bytes20860b rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20860d (o : Ordinary r) (h : Here r k root 0x20860d) :
    Put r k root 0x208611 4 (R r k 4 + 24) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x208611
    (add_r64_imm8_effect_step 0x20860d 0x48 0xc4 0x18 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x20860d 0x48 0xc4 0x18 (by decide) rfl rfl)
    h.dest.pc bytes20860d rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end Sched
end JobChannel.HTTPS.Agent.Low
