import Kernel.Proofs.RandomRunRoundSites
import Kernel.Proofs.RandomRunDec
import Kernel.Proofs.RandomRunMix

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def left (i : Nat) := BitVec.ofNat 32 (10-i)
def roundPc (i : Nat) : Addr := if i = 10 then 0x206b30 else 0x2069b0

structure Counted (x : View) (i : Nat) (pc : Addr) (y : View) : Prop
    extends BlockState x pc y where
  counter : y.regs[0].setWidth 32 = left i

def Round (x : View) (i : Nat) (y : View) := Counted x i (roundPc i) y

variable {x y : View} {i : Nat} {pc : Addr}

theorem startCount (h : BlockState x 0x206999 y) : Cert 3 y (Round x 0) := by
  apply Cert.atPc h.ip
  random_round_init [h.bp]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,h.ptr,h.frame⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [left]

theorem saveCount (hi : i < 10) (h : Round x i y) : Cert 1 y (Mixing x (left i) 0x2069b6) := by
  have ip : y.pc = 0x2069b0 := h.ip.trans (by simp [roundPc,Nat.ne_of_lt hi])
  apply Cert.atPc ip
  random_round_save [h.bp]
  apply Cert.done
  rw [h.bp,h.counter]
  refine ⟨⟨rfl,h.sp,h.bp,?_,localStore h.frame (by decide) (by decide)⟩,?_⟩
  · rw [read_past _ _ _ _ _ (by decide)]
    exact h.ptr
  · exact read_back _ 0x123fe0c (left i) (by decide) (by decide)

theorem reloadCount (h : Mixing x (left i) 0x206b11 y) : Cert 1 y (Counted x i 0x206b17) := by
  apply Cert.atPc h.ip
  random_round_reload [h.bp]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,h.ptr,h.frame⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.bp]
    exact h.saved

theorem left_dec (hi : i < 10) : left i - 1 = left (i+1) := by
  have eq : 10-i = 10-(i+1) + 1 := by omega
  unfold left
  rw [eq,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem afterDec (hi : i < 10) (f : StatusFlags) :
    (if condHolds 5#4 (decSpec f (left i)).2 then 0x2069b0#64 else 0x206b30#64) =
      roundPc (i+1) := by
  rw [dec_ne,left_dec hi]
  by_cases eq : i+1 = 10
  · simp [eq,left,roundPc]
  · have ne : left (i+1) ≠ 0#32 := by
      intro h
      have bound : 10-(i+1) < 2^32 := by omega
      have e := congrArg BitVec.toNat h
      rw [left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at e
      change 10 - (i+1) = 0 at e
      omega
    simp [roundPc,eq,ne]

theorem decrement (hi : i < 10) (h : Counted x i 0x206b28 y) :
    Cert 2 y (Round x (i+1)) := by
  apply Cert.atPc h.ip
  reg_step ip206b28 with [dec32,h.counter]
  direct_jcc32 ip206b2a to 0x2069b0 else 0x206b30
  apply Cert.done
  refine ⟨⟨?_,?_,?_,h.ptr,h.frame⟩,?_⟩
  · exact afterDec hi _
  · simp [h.sp]
  · simp [h.bp]
  · simp [dec_value]
    exact left_dec hi

structure ReadyOutput (x y : View) : Prop extends BlockState x 0x206b90 y where
  index : y.regs[0] = 0
  dest : y.regs[2] = 0x123fea0

theorem readyOutput (h : BlockState x 0x206b78 y) : Cert 3 y (ReadyOutput x) := by
  apply Cert.atPc h.ip
  random_round_done [h.bp]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,h.ptr,h.frame⟩,?_,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [Form.xor_self]
  · simp
    exact h.ptr

end Kernel.Proofs.Direct.RandomRun
