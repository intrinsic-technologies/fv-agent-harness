import Harness.Proofs.VmReload
import Harness.Proofs.VmUnmap
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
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

theorem op205525 (o : Ordinary r) (h : Here r k root 0x205525) :
    Put r k root 0x205528 2 (R r k 2 + R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205528
    (add_r64_r64_effect_step 0x205525 0x48 0xf2 (by decide) rfl)
    (add_r64_r64_effect_exact 0x205525 0x48 0xf2 (by decide) rfl)
    h.dest.pc bytes205525 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op205535 (o : Ordinary r) (h : Here r k root 0x205535) :
    Put r k root 0x205539 0 (if cc (stage r k) 7 then R r k 6 else R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205539
    (cmov_r64_r64_effect_step 0x205535 7 0x48 (by decide) 0xc6 rfl (cc (stage r k) 7))
    (cmov_r64_r64_effect_exact 0x205535 7 0x48 (by decide) 0xc6 rfl (cc (stage r k) 7))
    ⟨h.dest.pc,rfl⟩ bytes205535 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op205549 (o : Ordinary r) (h : Here r k root 0x205549) :
    Put r k root 0x20554d 1 (if cc (stage r k) 2 then R r k 2 else R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20554d
    (cmov_r64_r64_effect_step 0x205549 2 0x48 (by decide) 0xca rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x205549 2 0x48 (by decide) 0xca rfl (cc (stage r k) 2))
    ⟨h.dest.pc,rfl⟩ bytes205549 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op205550 (o : Ordinary r) (h : Here r k root 0x205550) :
    Put r k root 0x205554 1 (if cc (stage r k) 2 then R r k 6 else R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205554
    (cmov_r64_r64_effect_step 0x205550 2 0x48 (by decide) 0xce rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x205550 2 0x48 (by decide) 0xce rfl (cc (stage r k) 2))
    ⟨h.dest.pc,rfl⟩ bytes205550 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20556b (o : Ordinary r) (h : Here r k root 0x20556b) :
    Put r k root 0x20556e 6 (R r k 6 - R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20556e
    (sub_r64_r64_effect_step 0x20556b 0x48 0xd6 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x20556b 0x48 0xd6 (by decide) rfl)
    h.dest.pc bytes20556b rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op205572 (o : Ordinary r) (h : Here r k root 0x205572) :
    Put r k root 0x205578 2 ((BitVec.ofInt 32 (((R r k 6).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205578
    (imul_r32_r32_imm32_effect_step 0x205572 0xd6 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact 0x205572 0xd6 rfl 0xb823ee09)
    h.dest.pc bytes205572 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op205590 (o : Ordinary r) (h : Here r k root 0x205590) :
    Put r k root 0x205596 0 (R r k 0 + 4096) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205596
    (add_rax_imm32_effect_step 0x205590 0x48 0x1000 (by decide))
    (add_rax_imm32_effect_exact 0x205590 0x48 0x1000 (by decide))
    h.dest.pc bytes205590 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2055c2 (o : Ordinary r) (h : Here r k root 0x2055c2) :
    Put r k root 0x2055c5 10 (R r k 10 + R r k 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2055c5
    (add_r64_r64_effect_step 0x2055c2 0x4d 0xc2 (by decide) rfl)
    (add_r64_r64_effect_exact 0x2055c2 0x4d 0xc2 (by decide) rfl)
    h.dest.pc bytes2055c2 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem op2055c8 (o : Ordinary r) (h : Here r k root 0x2055c8) :
    Put r k root 0x2055cc 10 (if cc (stage r k) 4 then R r k 11 else R r k 10) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2055cc
    (cmov_r64_r64_effect_step 0x2055c8 4 0x4d (by decide) 0xd3 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x2055c8 4 0x4d (by decide) 0xd3 rfl (cc (stage r k) 4))
    ⟨h.dest.pc,rfl⟩ bytes2055c8 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem op205546 (o : Ordinary r) (h : Here r k root 0x205546) :
    Put r k root 0x205549 1 (R r k 6) ∧ cc (stage r (k+1)) 2 = cc (stage r k) 2 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x205549
    (mov_r64_r64_effect_step 0x205546 0x48 0xf1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x205546 0x48 0xf1 (by decide) rfl)
    h.dest.pc bytes205546 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result edge o).next o]
    change cc t 2 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

def vaAt (i : Nat) := num (0x100000000 + 4096*i)
def pteAt (s : Fin 16) (i : Nat) := Transfer.ptBase s + num (i*8)

theorem vaNat (i : Nat) (lt : i ≤ 16384) :
    (vaAt i).toNat = 0x100000000 + 4096*i := Transfer.wordNat (by omega)

theorem pteNat (s : Fin 16) {i : Nat} (lt : i < 16384) :
    (pteAt s i).toNat = (Transfer.ptBase s).toNat + i*8 ∧
    0x1a00000 ≤ (pteAt s i).toNat ∧ (pteAt s i).toNat + 8 ≤ 0x21a00000 := by
  have b : 0x1a00000 ≤ (Transfer.ptBase s).toNat ∧
      (Transfer.ptBase s).toNat + 16384*8 ≤ 0x21a00000 := by revert s; decide +kernel
  rw [pteAt,BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,by omega,by omega⟩

theorem vaStep (i : Nat) : vaAt i + 4096 = vaAt (i+1) := by
  change num _ + num 4096 = num _
  rw [Transfer.num_add]
  exact congrArg num (by omega)

theorem vaOffset (i : Nat) (lt : i < 16384) :
    (vaAt i >>> 26) = 64 ∧
    (vaAt i + 0xffffffff00000000) >>> 9 = num (i*8) ∧
    (vaAt i + 0xffffffff00000000) >>> 12 = num i ∧
    num i <<< 3 = num (i*8) := by
  have e : (vaAt i + 0xffffffff00000000).toNat = 4096*i := by
    rw [BitVec.toNat_add,vaNat _ (by omega)]
    change (0x100000000 + 4096*i + 0xffffffff00000000) % 2^64 = _
    omega
  refine ⟨?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_ushiftRight,vaNat _ (by omega),Nat.shiftRight_eq_div_pow]
    change _ = 64
    omega
  · rw [BitVec.toNat_ushiftRight,e,Nat.shiftRight_eq_div_pow,Transfer.wordNat (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight,e,Nat.shiftRight_eq_div_pow,Transfer.wordNat (by omega)]
    omega
  · rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Transfer.wordNat (by omega),Transfer.wordNat (by omega)]
    omega

theorem geFlag {x y : Word} (hf : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 3 = !(decide (x.toNat < y.toNat)) := by
  rw [cc,hf,condHolds_3,Refine.cmpSpec_CF]

end VmClock
end JobChannel.HTTPS.Agent.Low
