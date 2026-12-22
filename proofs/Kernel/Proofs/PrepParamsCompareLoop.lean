import Kernel.Proofs.PrepParamsCompareSites
import Kernel.Proofs.PrepParamsLengthState
import Kernel.Proofs.PrepParamsProbe
import Kernel.Proofs.PrepCopyLoop
import Kernel.Proofs.PrepRamGuards
import Kernel.Proofs.PrepCert

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure CompareInput (pc a b : Addr) (n : Nat) (x : View) : Prop where
  pcEq : x.pc = pc
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123fee0
  src : x.regs[7] = a
  tag : x.regs[6] = b
  len : x.regs[2] = bump n
  bank : Bank x.ram
  pos : 0 < n
  small : n < 2^64

structure CompareLoop (ret : Addr) (n : Nat) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = PrepCopy.next 0x206f20 0x206f36 n i
  idx : y.regs[1] = bump i
  sp : y.regs[4] = 0x123feb0
  keep : KeepsRegs [0,1,4,5,8] x.regs y.regs
  mem : y.ram = compareStack x.ram ret

def loaded (regs : Regs) (c d : UInt8) : Regs :=
  Vector.set (Vector.set regs 0 (c.toBitVec.setWidth 64)) 8 (d.toBitVec.setWidth 64)

variable {w : InitialWorld} {l : Loader} {x y : View} {i n count : Nat} {pc a b ret : Addr}
variable {xs ys : List UInt8} {Q : View → Prop}

theorem CompareLoop.fetch (h : CompareInput pc a b n x) (s : CompareLoop ret n x i y)
    (lt : i < n) (src : Bytes x.ram a xs) (tag : Bytes x.ram b ys)
    (ix : i < xs.length) (iy : i < ys.length) (mismatch : Bool)
    (branch : condHolds 5 (cmpSpec xs[i].toBitVec ys[i].toBitVec) = mismatch)
    (cont : ∀ flags, PrepCert.Cert w l count
      ⟨if mismatch then 0x206f3a else 0x206f2e,loaded y.regs xs[i] ys[i],flags,y.ram⟩ Q) :
    PrepCert.Cert w l (count+4) y Q := by
  have mem : Writes 0x123fef0 x.ram y.ram := by
    rw [s.mem]
    exact (compare_slots x.ram ret).1.mono (by decide)
  have left := mem.bytes src
  have right := mem.bytes tag
  have srcEq := (s.keep 7 (by decide) (by decide)).trans h.src
  have tagEq := (s.keep 6 (by decide) (by decide)).trans h.tag
  have ip : y.pc = 0x206f20 := s.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt lt])
  apply PrepCert.Cert.atPc ip
  prep_step ip206f20 with [srcEq,s.idx,left.load ix]
  · exact left.read ix
  prep_step ip206f24 with [PrepCert.Form.read8X,loadForm,ReadAction.eval,tagEq,s.idx,right.load iy]
  · exact right.read iy
  prep_step ip206f29 with [PrepCert.Form.cmpBytesX]
  prep_jcc ip206f2c to 0x206f3a else 0x206f2e
  rw [← branch] at cont
  exact cont _

theorem CompareLoop.cycle (h : CompareInput pc a b xs.length x)
    (src : Bytes x.ram a xs) (tag : Bytes x.ram b xs)
    (s : CompareLoop ret xs.length x i y) (lt : i < xs.length) :
    PrepCert.Cert w l 7 y (CompareLoop ret xs.length x (i+1)) := by
  have len := (s.keep 2 (by decide) (by decide)).trans h.len
  refine s.fetch h lt src tag lt lt false (by rw [neq_branch]; simp) ?_
  intro flags
  prep_step ip206f2e with [loaded,s.idx,bump_next]
  prep_step ip206f31 with [len,bump_next]
  prep_jcc ip206f34 to 0x206f20 else 0x206f36
  apply PrepCert.Cert.done
  refine ⟨?_,by simp,by simp [s.sp],?_,s.mem⟩
  · exact PrepCopy.forward_branch _ _ lt h.small
  · intro j hj keep
    have na : 0 ≠ j := fun eq => keep (by simp [eq])
    have nc : 1 ≠ j := fun eq => keep (by simp [eq])
    have n8 : 8 ≠ j := fun eq => keep (by simp [eq])
    simp [na,nc,n8]
    exact s.keep j hj keep

end Kernel.Proofs.Direct.PrepParams
