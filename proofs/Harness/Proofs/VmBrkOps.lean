import Harness.Proofs.VmMunmap
import X86Proofs.Instructions.Add.Generated.RM.Triple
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

theorem op2010c8 (o : Ordinary r) (h : Here r k root 0x2010c8) :
    Put r k root 0x2010ce 15 (4095) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2010ce
    (mov_r32_imm32_rex_effect_step 0x2010c8 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xfff)
    (mov_r32_imm32_rex_effect_exact 0x2010c8 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xfff)
    h.dest.pc bytes2010c8 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op2010ce (o : Ordinary r) (h : Here r k root 0x2010ce) (bx : R r k 3 = proc slot) :
    Put r k root 0x2010d5 15 (R r k 15 + D r k (field slot 752) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 3 (.d32 752)
  have eq : am.addr (stage r k) 0x2010d5 = field slot 752 := by
    change R r k 3 + 752 = _
    rw [bx]
    exact (show ∀ s : Fin 16, proc s + 752 = field s 752 from by decide +kernel) slot
  have rd := (h.bank.wr (fieldLoc slot (off := 752) (size := 8) (by decide))).toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2010d5) 64 = D r k (field slot 752) 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2010d5
    (add_r64_m64_effect_step_data 0x2010ce 0x4c (by decide) 7 am (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x2010ce 0x4c (by decide) 7 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2010ce) rfl rfl
  rw [←load]
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem op2010e6 (o : Ordinary r) (h : Here r k root 0x2010e6) :
    Put r k root 0x2010e9 2 (R r k 2 - R r k 14) ∧
    flags (stage r (k+1)) = cmpSpec (R r k 2) (R r k 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2010e9
    (sub_r64_r64_effect_step 0x2010e6 0x4c 0xf2 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2010e6 0x4c 0xf2 (by decide) rfl)
    h.dest.pc bytes2010e6 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result edge o).next o]
    exact exactFlags e.flags

theorem op2010e9 (o : Ordinary r) (h : Here r k root 0x2010e9) (fl : cc (stage r k) 3 = true) :
    Keep r k root 0x20115c ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h.dest 0x20115c
    (jcc_rel8_effect_step 0x2010e9 3 0x71)
    (jcc_rel8_effect_exact 0x2010e9 3 0x71)
    ⟨h.dest.pc,fun _ => by change (0x20115c:Word).toNat < 2^32; decide⟩ bytes2010e9 rfl
    (by change (if cc (stage r k) 3 then _ else _) = _; rw [fl]; rfl)
  refine ⟨keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp [jccEffect]) rfl)),?_⟩
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by simp [jccEffect]) rfl

theorem writeBreak (o : Ordinary r) (h : Here r k root 0x20116f)
    (addr : R r k 3 + 752 = a) (ok : loc a 8) :
    Write r k root 0x201176 a (R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 3 (.d32 752))
  have eq : am.addr (stage r k) 0x201176 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x201176 a (R r k 6) := by
    rw [←eq]
    exact store h.dest 0x201176 (R r k 6) wr
      (mov_m64_r64_effect_step_data 0x20116f 0x48 (by decide) 6 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x20116f 0x48 (by decide) 6 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes20116f) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

def breakIndex (v : Word) : Nat := (v.toNat + 4095 - 0x100000000) / 4096

theorem roundBreak (v : Word) (lo : 0x100000000 ≤ v.toNat) (hi : v.toNat ≤ 0x102000000) :
    (v + 4095) &&& 0xfffffffffffff000 = vaAt (breakIndex v) ∧ breakIndex v ≤ 8192 := by
  unfold breakIndex
  refine ⟨?_,by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,Transfer.maskNat _ _ 52 (by decide) (by decide),
    BitVec.toNat_add,vaNat _ (by omega)]
  change ((v.toNat + 4095) % 2^64 / 2^12 % 2^52) * 2^12 = _
  omega

end VmClock
end JobChannel.HTTPS.Agent.Low
