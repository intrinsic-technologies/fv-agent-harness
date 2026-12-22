import Kernel.Proofs.UserMapRunHugeSites
import Kernel.Proofs.UserMapRunReturn

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure Candidate (s : Fin 16) (va sp : Addr) (x : View) (ip : Addr) (y : View) : Prop
    extends Bounds s va sp x y where
  pc : y.pc = ip
  slot : y.regs[0] = bump s.val

structure Indexed (s : Fin 16) (va sp : Addr) (x : View) (ip : Addr) (y : View) : Prop
    extends Candidate s va sp x ip y where
  index : y.regs[7] = bump (largeIndex va)

variable {s : Fin 16} {va sp : Addr} {x y : View}

def firstCheck (va : Addr) : Addr :=
  if va.toNat < hugeVaBase then 0x207ced else 0x207c3b

def limitCheck (s : Fin 16) (va : Addr) : Addr :=
  if largeIndex va < UserImage.hugePages s then 0x207c83 else 0x207ced

theorem high_test (old : StatusFlags) (of af : Bool) (v : Addr) :
    condHolds 4#4 (shrSpec old of af 33 v).2 = (v >>> 33 == 0) := rfl

theorem first_check (va : Addr) :
    (if va >>> 33 == 0 then 0x207ced#64 else 0x207c3b#64) = firstCheck va := by
  have eq : va >>> 33 = 0#64 ↔ va.toNat < hugeVaBase := by
    rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    unfold hugeVaBase
    simp only [BitVec.reduceToNat]
    omega
  simp [firstCheck,eq]

theorem first_index (high : hugeVaBase ≤ va.toNat) :
    (0xfffffffe00000000#64 + va) >>> 21 = bump (largeIndex va) := by
  have sub : 0xfffffffe00000000#64 + va = va - 0x200000000#64 := by bv_kernel
  have lo : 0x200000000#64 ≤ va := high
  unfold largeIndex hugePageSize hugeVaBase
  rw [sub,addr_eq,BitVec.toNat_ushiftRight,BitVec.toNat_sub_of_le lo,Nat.shiftRight_eq_div_pow,
    bump,addr_nat (by omega),addr_nat (by omega)]

theorem last_check (s : Fin 16) (va : Addr) :
    (if condHolds 3#4 (cmpSpec (bump (largeIndex va)) (bump (UserImage.hugePages s)))
     then 0x207ced#64 else 0x207c83#64) = limitCheck s va := by
  have bound := UserImage.hugePages_bound s
  have small : largeIndex va < 2^64 := by unfold largeIndex hugePageSize; omega
  change (if !decide ((bump (largeIndex va)).toNat < (bump (UserImage.hugePages s)).toNat)
    then 0x207ced#64 else 0x207c83#64) = _
  rw [bump,bump,addr_nat small,addr_nat (by omega)]
  by_cases h : largeIndex va < UserImage.hugePages s <;> simp [limitCheck,h]

theorem check_high (a : Selected s va sp x y) (big : ¬ Small va) :
    Cert 3 y (Candidate s va sp x (firstCheck va)) := by
  apply Cert.atPc (a.pc.trans (ite_eq_right big))
  huge_begin [a.addr]
  apply Cert.done
  refine ⟨⟨⟨?_,?_,a.mem⟩,?_,?_,?_⟩,?_,?_⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa using a.base
  · simpa using a.size
  · simpa using a.addr
  · simp only [high_test]
    exact first_check va
  · simpa using a.slot

theorem calc_index (a : Candidate s va sp x (firstCheck va) y) (high : hugeVaBase ≤ va.toNat) :
    Cert 5 y (Indexed s va sp x 0x207c62) := by
  have pc : y.pc = 0x207c3b := a.pc.trans (ite_eq_right (Nat.not_lt_of_le high))
  apply Cert.atPc pc
  huge_capacity [a.addr,a.size,first_index high]
  simp only [UserImage.slot_nonempty,↓reduceIte]
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,a.mem⟩,?_,?_,?_⟩,rfl,?_⟩,?_⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa using a.base
  · simpa using a.size
  · simpa using a.addr
  · simpa using a.slot
  · simp

theorem check_limit (a : Indexed s va sp x 0x207c62 y) :
    Cert 7 y (Indexed s va sp x (limitCheck s va)) := by
  have clamp := UserImage.clamp s
  unfold UserImage.available at clamp
  apply Cert.atPc a.pc
  huge_limit [a.size,a.index,clamp]
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,a.mem⟩,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa using a.base
  · simpa using a.size
  · simpa using a.addr
  · exact last_check s va
  · simpa using a.slot
  · simpa using a.index

end Kernel.Proofs.Direct.UserMap
