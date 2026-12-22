import Harness.Proofs.VmAnonEntry
import Harness.Proofs.PipeWriteCapacity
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

abbrev noMemory : Word := 0xfffffffffffffff4
def missingAnon (v : Word) := (v.setWidth 32 &&& 32) = 0
instance (v : Word) : Decidable (missingAnon v) := by unfold missingAnon; infer_instance

theorem anonFlag (o : Ordinary r) (h : Here r k root 0x20119c) :
    Put r k root 0x20119f 0 (((R r k 0).setWidth 32 &&& 32).setWidth 64) ∧
    cc (stage r (k+1)) 4 = decide (missingAnon (R r k 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20119f
    (and_r32_imm8_effect_step 0x20119c 0xe0 32 rfl rfl)
    (and_r32_imm8_effect_exact 0x20119c 0xe0 32 rfl rfl)
    h.dest.pc bytes20119c rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · rw [cc,(Fetched.result edge o).next o]
    exact Channel.testFlags_zf (v := ((R r k 0).setWidth 32 &&& 32)) e.flags

def mmapEarly (len flags : Word) := len = 0 ∨ missingAnon flags
instance (len flags : Word) : Decidable (mmapEarly len flags) := by unfold mmapEarly; infer_instance

def mapFixed (v : Word) := (v.setWidth 8 &&& 16) ≠ 0
instance (v : Word) : Decidable (mapFixed v) := by unfold mapFixed; infer_instance

theorem fixedBit (v : Word) :
    (((v.setWidth 32 >>> 4) &&& 1).setWidth 64) = if mapFixed v then 1 else 0 := by
  have lo := Nat.and_mod_two_pow (a := v.toNat % 2^8) (b := 16) (n := 4)
  have hi := Nat.and_div_two_pow (a := v.toNat % 2^8) (b := 16) (n := 4)
  change _ = _ &&& 0 at lo
  change _ = _ &&& (2^1-1) at hi
  rw [Nat.and_zero] at lo
  rw [Nat.and_two_pow_sub_one_eq_mod] at hi
  have val : (((v.setWidth 32 >>> 4) &&& 1).setWidth 64).toNat = v.toNat / 16 % 2 := by
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth]
    change ((v.toNat % 2^32 / 2^4 &&& (2^1-1)) % 2^64) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have eq : ((v.setWidth 8 &&& 16) : BitVec 8).toNat = (v.toNat % 2^8 &&& 16) := by
    rw [BitVec.toNat_and,BitVec.toNat_setWidth]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [val]
  split
  · rename_i h
    have ne : (v.setWidth 8 &&& 16).toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq z)
    change _ = 1
    omega
  · rename_i h
    have z : (v.setWidth 8 &&& 16) = 0 := Classical.byContradiction h
    rw [z] at eq
    change 0 = _ at eq
    change _ = 0
    omega

theorem fixedShift (o : Ordinary r) (h : Here r k root 0x2011a1) :
    Put r k root 0x2011a5 8 (((R r k 8).setWidth 32 >>> 4).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2011a5
    (shr_r32_imm8_rex_effect_step 0x2011a1 0x41 0xe8 4 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x2011a1 0x41 0xe8 4 (by decide) rfl rfl)
    h.dest.pc bytes2011a1 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem fixedMask (o : Ordinary r) (h : Here r k root 0x2011a5) :
    Put r k root 0x2011a9 8 (((R r k 8).setWidth 32 &&& 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2011a9
    (and_r32_imm8_rex_effect_step 0x2011a5 0x41 0xe0 1 (by decide) rfl rfl)
    (and_r32_imm8_rex_effect_exact 0x2011a5 0x41 0xe0 1 (by decide) rfl rfl)
    h.dest.pc bytes2011a5 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem mmapCheck (o : Ordinary r) (h : Here r k root 0x201190)
    (room : Room sp 8) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) :
    if mmapEarly (R r k 2) (R r k 8) then
      ∃ l, Returned r k l root ret sp invalid (localStack sp)
    else
      Walk r k (k+12) root 0x20b710 (localStack sp) ∧
      R r (k+12) 1 = (if mapFixed (R r k 8) then 1 else 0) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 8 → R r (k+12) j = R r k j := by
  obtain ⟨a,regs⟩ := openAnon o h room ptr bytes201190 bytes201191
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o a.atEnd.dest 0x48 0xd2 (by decide) rfl rfl bytes201194
  have b : Keep r (k+2) root 0x201197 := keep a.atEnd.bank test
  change cc (stage r (k+3)) 4 = decide (R r (k+2) 2 = 0) at hz
  rw [regs 2 (by decide) (by decide)] at hz
  by_cases zero : R r k 2 = 0
  · rw [ite_eq_left (show mmapEarly (R r k 2) (R r k 8) from Or.inl zero)]
    have c : Keep r (k+3) root 0x2011b2 := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 4 0x19 true (hz.trans (decide_eq_true zero)) bytes201197 (by decide))
    exact ⟨_,rejectAnon o (a.next c.atEnd (b.trail.trans c.trail) (by rw [c.regs,b.regs]))
      top low bytes2011b2 bytes2011b9 bytes2011ba⟩
  have c : Keep r (k+3) root 0x201199 := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 4 0x19 false (hz.trans (decide_eq_false zero)) bytes201197 (by decide))
  have d : Put r (k+4) root 0x20119c 0 (((R r (k+4) 8).setWidth 32).setWidth 64) :=
    put c.atEnd.bank (Channel.mov32RRRexStep o c.atEnd.dest 0x44 0xc0 (by decide) rfl bytes201199)
  obtain ⟨e,fg⟩ := anonFlag o d.atEnd
  have e32 (w : BitVec 32) : (w.setWidth 64).setWidth 32 = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega
  rw [d.val,c.regs,b.regs,regs 8 (by decide) (by decide)] at fg
  have fl : cc (stage r (k+6)) 4 = decide (missingAnon (R r k 8)) := by
    rw [fg,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    unfold missingAnon
    rw [e32]
  have mid := ((b.trail.trans c.trail).trans d.trail).trans e.trail
  have r4 : R r (k+6) 4 = R r (k+2) 4 := by
    rw [e.other 4 (by decide),d.other 4 (by decide),c.regs,b.regs]
  by_cases mis : missingAnon (R r k 8)
  · rw [ite_eq_left (show mmapEarly (R r k 2) (R r k 8) from Or.inr mis)]
    have f : Keep r (k+6) root 0x2011b2 := keep e.atEnd.bank
      (cond8 o e.atEnd.dest 4 0x11 true (fl.trans (decide_eq_true mis)) bytes20119f (by decide))
    exact ⟨_,rejectAnon o (a.next f.atEnd (mid.trans f.trail) ((f.regs 4).trans r4))
      top low bytes2011b2 bytes2011b9 bytes2011ba⟩
  have good : ¬mmapEarly (R r k 2) (R r k 8) := fun bad => bad.elim zero mis
  rw [ite_eq_right good]
  have f : Keep r (k+6) root 0x2011a1 := keep e.atEnd.bank
    (cond8 o e.atEnd.dest 4 0x11 false (fl.trans (decide_eq_false mis)) bytes20119f (by decide))
  have g := fixedShift o f.atEnd
  have u := fixedMask o g.atEnd
  have v : Put r (k+9) root 0x2011ac 1 (((R r (k+9) 8).setWidth 32).setWidth 64) :=
    put u.atEnd.bank (Channel.mov32RRRexStep o u.atEnd.dest 0x44 0xc1 (by decide) rfl bytes2011a9)
  have tail := ((f.trail.trans g.trail).trans u.trail).trans v.trail
  obtain ⟨tr,ps,bp,more⟩ := tailAnon o (a.next v.atEnd (mid.trans tail) (by
    rw [v.other 4 (by decide),u.other 4 (by decide),g.other 4 (by decide),f.regs,r4]))
    0xa55e bytes2011ac bytes2011ad (by decide)
  refine ⟨tr,?_,?_⟩
  · rw [more 1 (by decide) (by decide),v.val,u.val,g.val,f.regs,e.other 8 (by decide),
      d.other 8 (by decide),c.regs,b.regs,regs 8 (by decide) (by decide),e32,e32,fixedBit]
  · intro j x y z
    by_cases s : j = 4
    · subst j; exact ps.trans ptr.symm
    by_cases t : j = 5
    · subst j; exact bp
    rw [more j s t,v.other j y,u.other j z,g.other j z,f.regs,e.other j x,d.other j x,c.regs,b.regs,
      regs j s t]

end VmClock
open VmClock

theorem sys_mmap_early (o : Ordinary r) (h : Here r k root 0x201190)
    (room : Room sp 8) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (bad : mmapEarly (R r k 2) (R r k 8)) :
    ∃ l, Returned r k l root ret sp invalid (localStack sp) := by
  have run := mmapCheck o h room ptr top low
  rw [ite_eq_left bad] at run
  exact run

end JobChannel.HTTPS.Agent.Low
