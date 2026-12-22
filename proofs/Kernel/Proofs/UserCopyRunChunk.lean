import Kernel.Proofs.UserCopyRunTranslate

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def chunk (va len : Addr) := min len.toNat (4096 - va.toNat%4096)
def sizePC (wr : Bool) : Addr := if wr then 0x205c3d else 0x205a0d
def copyPC (wr : Bool) : Addr := if wr then 0x205c55 else 0x205a25
def backPC (wr : Bool) : Addr := if wr then 0x205c20 else 0x2059f0

structure Physical (wr : Bool) (s dst src len p : Addr) (x y : View) : Prop extends
    Cursors s dst src len y where
  pc : y.pc = if p = 0 then backPC wr else sizePC wr
  pa : y.regs[12] = p
  mem : y.ram = x.ram

structure Sized (wr : Bool) (s dst src len p : Addr) (x y : View) : Prop extends
    Cursors s dst src len y where
  pc : y.pc = copyPC wr
  pa : y.regs[12] = p
  count : y.regs[13] = bump (chunk (vaOf wr dst src) len)
  mem : y.ram = x.ram

variable {wr : Bool} {s dst src len p va : Addr} {x y z : View}

theorem physical (pc : x.pc = translatedPC wr) (c : Cursors s dst src len x)
    (pa : x.regs[0] = p) : Cert 3 x (Physical wr s dst src len p x) := by
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc pc
  cases wr
  case' false => bulk_from_physical [pa]
  case' true => bulk_to_physical [pa]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,rfl⟩
    all_goals simp [c.sp,c.bp,c.bx,c.srcReg,c.dstReg,test,backPC,sizePC]

theorem chunk_bounds (va : Addr) (ne : len ≠ 0) :
    0 < chunk va len ∧ chunk va len ≤ len.toNat ∧ chunk va len ≤ 4096 - va.toNat%4096 := by
  have nz : len.toNat ≠ 0 := fun h => ne (BitVec.eq_of_toNat_eq h)
  unfold chunk
  omega

theorem low12 (va : Addr) : ((va.setWidth 32 &&& 4095#32).setWidth 64).toNat = va.toNat%4096 := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_setWidth]
  change (va.toNat % 2^32 &&& (2^12-1)) % 2^64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem take_min (va len : Addr) :
    let r : Addr := 4096#64 - (va.setWidth 32 &&& 4095#32).setWidth 64
    (if condHolds 3#4 (cmpSpec r len) then len else r) = bump (chunk va len) := by
  intro r
  have rn : r.toNat = 4096 - va.toNat%4096 := by
    unfold r
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def,low12]
      simp only [BitVec.reduceToNat]
      omega),low12]
    rfl
  have above (a b : Addr) : condHolds 3#4 (cmpSpec a b) = decide (b.toNat ≤ a.toNat) :=
    PrepParams.cmp_jae _ _
  apply BitVec.eq_of_toNat_eq
  rw [above,bump,BitVec.toNat_ofNat,chunk]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem size (a : Physical wr s dst src len p x y) (nz : p ≠ 0) :
    Cert 6 y (Sized wr s dst src len p x) := by
  apply Cert.atPc (a.pc.trans (ite_eq_right nz))
  cases wr
  case' false =>
    bulk_from_count [a.srcReg,a.bx,PrepCert.Form.move32X,PrepPci.andEax,
      UserAlloc.and_value,UserMap.sub64,Form.sub_value]
  case' true =>
    bulk_to_count [a.dstReg,a.bx,PrepCert.Form.move32X,PrepPci.andEax,
      UserAlloc.and_value,UserMap.sub64,Form.sub_value]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,a.mem⟩
    · simp [a.sp]
    · simp [a.bp]
    · simp [a.bx]
    · simp [a.srcReg]
    · simp [a.dstReg]
    · simp [a.pa]
    · simp
      exact take_min _ _

end Kernel.Proofs.Direct.UserCopy.Bulk
