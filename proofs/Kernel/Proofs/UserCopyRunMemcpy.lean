import Kernel.Proofs.UserCopyRunChunk
import Kernel.Proofs.HighCopyRanges

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def memcpyRet (wr : Bool) : Addr := if wr then 0x205c7c else 0x205a4c
def outArg (wr : Bool) (dst p : Addr) := if wr then HighCopy.kva p else dst
def inArg (wr : Bool) (src p : Addr) := if wr then src else HighCopy.kva p
def count (wr : Bool) (dst src len : Addr) := chunk (vaOf wr dst src) len

structure ToCopy (wr : Bool) (s dptr sptr remain p : Addr) (x y : View) : Prop extends
    HighCopy.Args (s-16) (memcpyRet wr) (outArg wr dptr p) (inArg wr sptr p)
      (count wr dptr sptr remain) y where
  mem : y.ram = memStore x.ram (s-8) (memcpyRet wr)
  bp : y.regs[5] = s+64
  bx : y.regs[3] = remain
  src : y.regs[14] = sptr
  dst : y.regs[15] = dptr
  pa : y.regs[12] = p
  size : y.regs[13] = bump (count wr dptr sptr remain)

variable {wr : Bool} {s dst src len p d a : Addr} {x y z : View}

theorem copyCall (h : Sized wr s dst src len p x y) (high : 2^32 ≤ p.toNat)
    (area : Inside Workspace (s-16) 16) : Cert 9 y (ToCopy wr s dst src len p x) := by
  have stack : Inside Workspace (s-8) 8 := by rw [← shift]; exact area.sub 8 8 (by decide)
  have top := HighCopy.high_bits high
  have keep (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr top)
  apply Cert.atPc h.pc
  cases wr
  case' false => bulk_from_memcpy [h.pa,h.sp,keep]
  case' true => bulk_to_memcpy [h.pa,h.sp,keep]
  all_goals
    apply Cert.done
    refine ⟨⟨rfl,?_,?_,?_,?_,area,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [h.sp] using (shift (s := s)).symm
    · simp [h.dstReg,HighCopy.kva,outArg] <;> exact BitVec.add_comm _ _
    · simp [h.srcReg,HighCopy.kva,inArg] <;> exact BitVec.add_comm _ _
    · simp [h.count,count]
    · rw [shift]; simp [h.sp,memcpyRet,word64_at]
    · simp [h.mem,h.sp,memcpyRet]
    · simp [h.bp]
    · simp [h.bx]
    · simp [h.srcReg]
    · simp [h.dstReg]
    · simp [h.pa]
    · simp [h.count,count]

structure Copied (wr : Bool) (s dst src len p : Addr) (y : View) : Prop extends
    Cursors s dst src len y where
  pc : y.pc = memcpyRet wr
  pa : y.regs[12] = p
  size : y.regs[13] = bump (count wr dst src len)

theorem ToCopy.resume (h : ToCopy wr s dst src len p x y)
    (t : HighCopy.Post (s-16) (memcpyRet wr) (outArg wr dst p) d a (count wr dst src len) y z) :
    Copied wr s dst src len p z :=
  ⟨⟨t.sp.trans (BitVec.sub_add_cancel _ _),
    (t.regs 5 (by decide) (by decide)).trans h.bp,
    (t.regs 3 (by decide) (by decide)).trans h.bx,
    (t.regs 14 (by decide) (by decide)).trans h.src,
    (t.regs 15 (by decide) (by decide)).trans h.dst⟩,t.pc,
    (t.regs 12 (by decide) (by decide)).trans h.pa,
    (t.regs 13 (by decide) (by decide)).trans h.size⟩

structure Advanced (wr : Bool) (s dst src len : Addr) (x y : View) : Prop extends
    Cursors s (dst+bump (count wr dst src len)) (src+bump (count wr dst src len))
      (len-bump (count wr dst src len)) y where
  pc : y.pc = loopPC wr
  mem : y.ram = x.ram

theorem advance (h : Copied wr s dst src len p x) (nz : p ≠ 0) :
    Cert 6 x (Advanced wr s dst src len x) := by
  have ne : p ≠ 0#64 := nz
  have no (af : Bool) : condHolds 4#4 (testSpec af p p) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr ne)
  apply Cert.atPc h.pc
  cases wr
  case' false =>
    bulk_from_back [h.srcReg,h.dstReg,h.bx,h.size,UserMap.sub64,Form.sub_value]
    bulk_from_more [h.pa]
  case' true =>
    bulk_to_back [h.srcReg,h.dstReg,h.bx,h.size,UserMap.sub64,Form.sub_value]
    bulk_to_more [h.pa]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,rfl⟩
    all_goals simp [h.sp,h.bp,no,loopPC]

end Kernel.Proofs.Direct.UserCopy.Bulk
