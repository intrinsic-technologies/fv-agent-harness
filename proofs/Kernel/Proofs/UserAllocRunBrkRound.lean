import Kernel.Proofs.UserAllocRunBrkEntry
import Kernel.Proofs.UserAllocRunSpan

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86Proofs.Refine.Masks
open Kernel.Proofs.Direct.UserAlloc (brkCur BrkBounds pageUp indexOf4K cursor4K cursor4K_nat
  and64Imm32 and_value)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def oldTop (s : Fin 16) (x : View) := pageUp (brkCur x.ram s)
def newTop (x : View) := pageUp x.regs[6]

structure Top (a : Addr) : Prop where
  bound : indexOf4K a ≤ 8192
  cursor : a = cursor4K (indexOf4K a)

variable {s : Fin 16} {x y : View} {a b : Addr}

theorem pageTop (lo : 0x100000000 ≤ a.toNat) (hi : a.toNat ≤ 0x102000000) :
    Top (pageUp a) := by
  have eq : (pageUp a).toNat = 4096 * ((a.toNat + 4095) / 4096) := by
    rw [pageUp,BitVec.toNat_and]
    change (a + 0xfff#64).toNat &&& (2^64 - 2^12) = _
    rw [and_two_pow_sub_two_pow _ 64 12 (by decide), BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  have bound : indexOf4K (pageUp a) ≤ 8192 := by unfold indexOf4K; omega
  refine ⟨bound,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [cursor4K_nat (by omega),indexOf4K]
  omega

theorem old_top (b : BrkBounds x.ram s) : Top (oldTop s x) :=
  pageTop (Nat.le_trans b.lo b.order) b.hi

theorem new_top (b : BrkBounds x.ram s) (ok : allowed s x) : Top (newTop x) :=
  pageTop (Nat.le_trans b.lo ok.1) ok.2

theorem Top.addr (h : Top a) : a.toNat = 0x100000000 + indexOf4K a * 4096 :=
  (congrArg BitVec.toNat h.cursor).trans (cursor4K_nat (Nat.le_trans h.bound (by decide)))

theorem Top.order (ha : Top a) (hb : Top b) : a.toNat ≤ b.toNat ↔ indexOf4K a ≤ indexOf4K b := by
  have := ha.addr
  have := hb.addr
  omega

structure Rounded (s : Fin 16) (x : View) (pc : Addr) (y : View) : Prop extends Entered s x pc y where
  future : y.regs[14] = newTop x
  prior : y.regs[15] = oldTop s x
  size : y.regs[2] = oldTop s x - newTop x
  flags : StatusFlags.ofRFLAGS y.flags = cmpSpec (oldTop s x) (newTop x)

theorem round (h : Entered s x 0x2010c1 y) :
    Cert 8 y (Rounded s x (if (newTop x).toNat ≤ (oldTop s x).toNat then 0x20115c else 0x2010eb)) := by
  apply Cert.atPc h.rip
  slot_step ip2010c1 with [h.arg]
  slot_step ip2010c8 with []
  slot_step ip2010ce with [Direct.Form.addLoad64,h.proc,h.cur,BitVec.add_comm 0xfff#64 (brkCur x.ram s)]
  · exact fieldInput s (off := 0x2f0) (by decide)
  slot_step ip2010d5 with [and64Imm32,and_value]
  slot_step ip2010dc with [and64Imm32,and_value]
  slot_step ip2010e3 with []
  slot_step ip2010e6 with [Direct.UserMap.sub64,Direct.UserMap.sub_value]
  refine Cert.jcc ip2010e9 0x20115c 0x2010eb (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,h.ram⟩,?_,?_,?_,?_⟩
  · change (if condHolds 3#4 (cmpSpec (oldTop s x) (newTop x)) then _ else _) = _
    have jae : condHolds 3#4 (cmpSpec (oldTop s x) (newTop x)) =
        decide ((newTop x).toNat ≤ (oldTop s x).toNat) := PrepParams.cmp_jae _ _
    simp only [jae,decide_eq_true_eq]
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.proc
  · simpa using h.arg
  · simp [newTop,pageUp]
  · simp [oldTop,pageUp]
  · simp [oldTop,newTop,pageUp]
  · exact StatusFlags.ofRFLAGS_store _ _

theorem compareTop (h : Rounded s x 0x20115c y) :
    Cert 1 y (Rounded s x (if (oldTop s x).toNat ≤ (newTop x).toNat then 0x20116f else 0x20115e)) := by
  refine Cert.jcc ip20115c 0x20116f 0x20115e (by decide +kernel) rfl (by decide) h.rip ?_
  apply Cert.done
  refine ⟨⟨?_,h.sp,h.bp,h.proc,h.arg,h.ram⟩,h.future,h.prior,h.size,h.flags⟩
  have jbe : condHolds 6 (cmpSpec (oldTop s x) (newTop x)) =
      decide ((oldTop s x).toNat ≤ (newTop x).toNat) := PrepParams.cmp_jbe _ _
  simp only [h.flags,jbe,decide_eq_true_eq]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
