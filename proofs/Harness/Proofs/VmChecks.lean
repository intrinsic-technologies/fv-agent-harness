import Harness.Proofs.VmFsBase
import Harness.Proofs.ProbePages
import Harness.Proofs.ClockBytes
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

abbrev invalid : Word := 0xffffffffffffffea

structure Returned (r : KernelRun) (k l : Nat) (root ret sp result : Word)
    (writes : Nat → Prop) : Prop extends Walk r k l root ret writes where
  rsp : R r l 4 = sp + 8
  answer : R r l 0 = result

theorem retAfter {A : Nat → Prop} (o : Ordinary r) (h : Here r l root p)
    (tr : Trail r k l A) (ptr : R r l 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (miss : ∀ y, A y → y < sp.toNat)
    (ax : R r l 0 = w) (part : Slice p [0xc3]) :
    Returned r k (l+1) root ret sp w A := by
  have c : Contains (M r l) sp ret := top.above (Nat.le_refl _) (by
    intro x lo hi
    exact tr.byte x (.inl hi) (fun e => Nat.not_lt_of_ge lo (miss _ e)))
  have u := returning o h ptr c low part
  exact ⟨⟨u.atEnd,tr.after u.trail⟩,u.val,(u.other 0 (by decide)).trans ax⟩

theorem sameRet (o : Ordinary r) (h : Here r l root p) (tr : Trail r k l noWrite)
    (ptr : R r l 4 = sp) (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (ax : R r l 0 = w) (part : Slice p [0xc3]) :
    Returned r k (l+1) root ret sp w noWrite :=
  retAfter o h tr ptr top low (fun _ e => False.elim e) ax part

theorem diffFlag {n : Nat} {x y : BitVec n} (hf : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 5 = decide (x ≠ y) := by
  rw [cc,hf,cmpNe]
  simp [BitVec.toNat_inj]

def accepts (va : Word) := va &&& 0xfffffffffc000fff = 0x100000000
instance (va : Word) : Decidable (accepts va) := by unfold accepts; infer_instance

theorem accepts_iff (va : Word) : accepts va ↔
    0x100000000 ≤ va.toNat ∧ va.toNat < 0x104000000 ∧ va.toNat % 4096 = 0 := by
  have mask : (0xfffffffffc000fff : Word) = ~~~(0x3fff000 : Word) := by decide
  have decomp : va &&& 0xfffffffffc000fff = va - (va &&& 0x3fff000) := by
    rw [mask]
    let m : Word := 0x3fff000
    have dis : (va &&& m) &&& (va &&& ~~~m) = 0 := by
      rw [←BitVec.and_assoc,BitVec.and_comm (va &&& m) va,←BitVec.and_assoc,
        BitVec.and_self,BitVec.and_assoc,BitVec.and_not_self]
      exact BitVec.and_zero
    have split : (va &&& ~~~m) + (va &&& m) = va := by
      rw [BitVec.add_comm,BitVec.add_eq_or_of_and_eq_zero _ _ dis,
        ←BitVec.and_or_distrib_left,BitVec.or_not_self,BitVec.and_allOnes]
    exact (BitVec.add_sub_cancel (va &&& ~~~m) (va &&& m)).symm.trans
      (congrArg (fun x => x - (va &&& m)) split)
  unfold accepts
  rw [decomp,←BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_and,
    Transfer.maskNat _ _ 14 (by decide) (by decide)]
  change _ = 0x100000000 ↔ _
  omega

theorem pageBudget (s : Fin 16) (j : Nat) (hj : j < 16384) :
    (c6iMetalLayout.slotBase s + num (j*4096)).toNat = (c6iMetalLayout.slotBase s).toNat + j*4096 ∧
    j*4096 + 4096 ≤ c6iMetalLayout.slotSize s := by
  have b : (c6iMetalLayout.slotBase s).toNat + 0x4000000 < 2^64 ∧
      0x4000000 ≤ c6iMetalLayout.slotSize s := by revert s; decide +kernel
  rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

theorem userMapGuard (o : Ordinary r) (h : Here r k root 0x2053e0) :
    Walk r k (k+6) root (if accepts (R r k 6) then 0x205404 else 0x20549e) noWrite ∧
    R r (k+6) 0 = invalid ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → R r (k+6) j = R r k j := by
  have a : Put r k root 0x2053e3 1 (R r k 6) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xf1 (by decide) rfl bytes2053e0)
  have b : Put r (k+1) root 0x2053ea 1 (R r (k+1) 1 &&& 0xfffffffffc000fff) :=
    put a.atEnd.bank (Trap.and64Imm32Step o a.atEnd.dest 0x48 0xe1 0xfc000fff
      (by decide) rfl rfl bytes2053e3)
  have c : Put r (k+2) root 0x2053f1 0 invalid := put b.atEnd.bank
    (Trap.mov64Imm32Step o b.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea bytes2053ea)
  have d : Put r (k+3) root 0x2053fb 2 0x100000000 := put c.atEnd.bank
    (Dispatch.mov64Imm64Step o c.atEnd.dest 0x48 0xba (by decide) (by unfold MovImmOpcode; decide)
      0x100000000 bytes2053f1)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o d.atEnd.dest 0x48 0xd1 (by decide) rfl bytes2053fb
  have e : Keep r (k+4) root 0x2053fe := keep d.atEnd.bank cmp
  have flag : cc (stage r (k+5)) 5 = decide (¬accepts (R r k 6)) := by
    change flags _ = cmpSpec (R r (k+4) 1) (R r (k+4) 2) at hf
    rw [d.val,d.other 1 (by decide),c.other 1 (by decide),b.val,a.val] at hf
    exact diffFlag hf
  have f : Keep r (k+5) root (if accepts (R r k 6) then 0x205404 else 0x20549e) := by
    have u := keep e.atEnd.bank (cond32 o e.atEnd.dest 5 0x9a _ flag bytes2053fe (by decide))
    by_cases ok : accepts (R r k 6) <;> simp only [ok,not_true_eq_false,not_false_eq_true,
      decide_true,decide_false,↓reduceIte,Bool.false_eq_true] at u ⊢ <;> exact u
  refine ⟨⟨f.atEnd,((((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail).trans f.trail⟩,
    ?_,fun j x y z => ?_⟩
  · rw [f.regs,e.regs,d.other 0 (by decide),c.val]
  · rw [f.regs,e.regs,d.other j z,c.other j x,b.other j y,a.other j y]

end VmClock
open VmClock

theorem user_map_page_invalid (o : Ordinary r) (h : Here r k root 0x2053e0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (bad : ¬ accepts (R r k 6)) :
    Returned r k (k+7) root ret sp invalid noWrite := by
  obtain ⟨a,ax,regs⟩ := userMapGuard o h
  rw [ite_eq_right bad] at a
  exact sameRet o a.atEnd a.trail ((regs 4 (by decide) (by decide) (by decide)).trans ptr)
    top low ax bytes20549e

theorem sys_clock_gettime_invalid (o : Ordinary r) (h : Here r k root 0x206da0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (bad : 1 < (R r k 6).toNat) :
    Returned r k (k+4) root ret sp invalid noWrite := by
  have a : Put r k root 0x206da7 0 invalid := put h.bank
    (Trap.mov64Imm32Step o h.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea bytes206da0)
  obtain ⟨cmp,hf⟩ := Dispatch.cmp64Imm8Step o a.atEnd.dest 0x48 0xfe 1 (by decide) rfl rfl bytes206da7
  have b : Keep r (k+1) root 0x206dab := keep a.atEnd.bank cmp
  have flag : cc (stage r (k+2)) 7 = true := by
    change flags _ = cmpSpec (R r (k+1) 6) (1 : Word) at hf
    rw [cc,hf,a.other 6 (by decide),Channel.cmpSpec_ja]
    exact decide_eq_true bad
  have c : Keep r (k+2) root 0x206e50 :=
    keep b.atEnd.bank (cond32 o b.atEnd.dest 7 0x9f true flag bytes206dab (by decide))
  exact sameRet o c.atEnd ((a.trail.trans b.trail).trans c.trail)
    (by rw [c.regs,b.regs,a.other 4 (by decide),ptr]) top low
    (by rw [c.regs,b.regs,a.val]) bytes206e50

end JobChannel.HTTPS.Agent.Low
