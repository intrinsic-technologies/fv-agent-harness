import Harness.Proofs.VmGrowth
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem op2010fa (o : Ordinary r) (h : Here r k root 0x2010fa) :
    Put r k root 0x2010fd 13 (mergeGPR 8 (1#8) (R r k 13)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2010fd
    (mov_r8_imm8_rex_effect_step 0x2010fa 0x41 (by decide) 0xb5 (by decide) 1)
    (mov_r8_imm8_rex_effect_exact 0x2010fa 0x41 (by decide) 0xb5 (by decide) 1)
    h.dest.pc bytes2010fa rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op201110 (o : Ordinary r) (h : Here r k root 0x201110) :
    Put r k root 0x201117 12 (R r k 12 + 4096) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x201117
    (add_r64_imm32_effect_step 0x201110 0x49 0xc4 0x1000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x201110 0x49 0xc4 0x1000 (by decide) rfl rfl)
    h.dest.pc bytes201110 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem saveBreak (o : Ordinary r) (h : Here r k root 0x2010eb)
    (addr : R r k 5 + 0xffffffffffffffd0 = a) (ok : loc a 8) :
    Write r k root 0x2010ef a (R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xd0))
  have eq : am.addr (stage r k) 0x2010ef = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x2010ef a (R r k 6) := by
    rw [←eq]
    exact store h.dest 0x2010ef (R r k 6) wr
      (mov_m64_r64_effect_step_data 0x2010eb 0x48 (by decide) 6 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x2010eb 0x48 (by decide) 6 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes2010eb) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem op201108 (o : Ordinary r) (h : Here r k root 0x201108) :
    Keep r k root 0x201110 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  let pre : List UInt8 := []
  have hlen : nopMemLen pre am = 8 := by decide
  obtain ⟨t,step,e⟩ := plain h.dest 0x201110
    (nop_m_effect_step 0x201108 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x201108 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.dest.pc (by rw [show encodeNopM pre am = [0x0f,0x1f,0x84,0,0,0,0,0] by decide]; exact bytes201108) (by rw [hlen]; rfl) rfl
  exact keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

theorem testR13 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x45,0x84,0xed]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide ((reg (stage r k) 13).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r8_r8_rex_effect_step p 0x45 0xed (by decide) rfl)
    (test_r8_r8_rex_effect_exact p 0x45 0xed (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = (((reg (stage r k) 13).setWidth 8 &&& (reg (stage r k) 13).setWidth 8) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide ((reg (stage r k) 13).setWidth 8 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20111a (o : Ordinary r) (h : Here r k root 0x20111a) (c : Bool)
    (hc : cc (stage r k) 2 = c) :
    Put r k root 0x20111e 13 (mergeGPR 8 (if c then 1#8 else 0#8) (R r k 13)) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h.dest 0x20111e
    (setcc_r8_rex_effect_step 0x20111a 2 0x41 (by decide) 0xc5 rfl c)
    (setcc_r8_rex_effect_exact 0x20111a 2 0x41 (by decide) 0xc5 rfl c)
    ⟨h.dest.pc,hc⟩ bytes20111a rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl

theorem op20114b (o : Ordinary r) (h : Here r k root 0x20114b) (bp : R r k 5 = down sp 8)
    (room : Room sp 56) :
    Put r k root 0x20114f 6 (D r k (down sp 56) 64) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 5 (.d8 0xd0)
  have eq : am.addr (stage r k) 0x20114f = down sp 56 := by
    change R r k 5 + 0xffffffffffffffd0 = _
    rw [bp]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have rd := (h.bank.wr (room.more 56 (by decide)).loc).toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x20114f) 64 = D r k (down sp 56) 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,step,e⟩ := plain h.dest 0x20114f
    (mov_r64_m64_effect_step_data 0x20114b 0x48 (by decide) 6 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20114b 0x48 (by decide) 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes20114b) rfl rfl
  rw [←load]
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl

end VmClock
end JobChannel.HTTPS.Agent.Low
