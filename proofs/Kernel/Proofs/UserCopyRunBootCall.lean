import Kernel.Proofs.UserCopyRunBootCheck

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem CallData.bootBound {i : Fin 16} {s : Addr} {m : Ram} (data : CallData i s m) :
    0x62a9dc ≤ (s-8).toNat := by
  have sub : (s-8).toNat + 8 = s.toNat := data.sub
  have := data.lo
  omega

end Kernel.Proofs.Direct.UserCopy

namespace Kernel.Proofs.Direct.UserCopy.Boot.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s dst src len p : Addr} {i : Fin 16} {x y : View}

theorem lookup (pc : x.pc = lookupPC true) (a : Cursors s dst src len x)
    (slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val)
    (data : CallData i s x.ram) (hi : s.toNat + 80 ≤ 0x123fff8) :
    GuardCert 3 x (Lookup true i s dst src x) := by
  have stack := data.area
  have input := slot_input data hi
  have ix : x.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [a.bp]; simp [BitVec.add_assoc]
  apply GuardCert.atPc pc
  journal_direct_step ip205c2a with []
  · direct_guard [ix,a.sp]
  journal_direct_step ip205c2d with []
  refine GuardCert.call ip205c30 0x207b90 0x205c35 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [ix,a.sp]
  · simpa [a.sp] using data.bootBound
  apply GuardCert.done
  refine ⟨data.invoke rfl ?_ ?_ ?_ ?_ (by decide),?_,?_⟩
  · simp [a.dstReg,vaOf]
  · simpa [ix] using slot
  · simp [a.sp]
  · simp [a.sp,translatedPC]
  · simp [a.sp,translatedPC]
  intro j hj keep
  simp at keep
  simp (disch := omega)

theorem copyCall (h : Sized true s dst src len p x y) (high : 2^32 ≤ p.toNat)
    (area : Inside Workspace (s-16) 16) (lo : 0x62a9dc ≤ (s-8).toNat) :
    GuardCert 9 y (ToCopy true s dst src len p x) := by
  have stack : Inside Workspace (s-8) 8 := by rw [← shift]; exact area.sub 8 8 (by decide)
  have top := HighCopy.high_bits high
  have keep (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr top)
  apply GuardCert.atPc h.pc
  journal_direct_step ip205c55 with []
  journal_reg_step ip205c58 with [h.pa,h.sp,keep]
  journal_reg_step ip205c5c with [h.pa,h.sp,keep]
  journal_reg_step ip205c66 with [h.pa,h.sp,keep]
  journal_reg_step ip205c6a with [h.pa,h.sp,keep]
  journal_reg_step ip205c6d with [h.pa,h.sp,keep]
  journal_direct_step ip205c71 with []
  journal_direct_step ip205c74 with []
  refine GuardCert.call ip205c77 0x206e60 0x205c7c (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [h.pa,h.sp,keep]
  · simpa [h.sp] using lo
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,area,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.sp] using (shift (s := s)).symm
  · simp [HighCopy.kva,outArg] <;> exact BitVec.add_comm _ _
  · simp [h.srcReg,inArg]
  · simp [h.count,count]
  · rw [shift]; simp [h.sp,memcpyRet,word64_at]
  · simp [h.mem,h.sp,memcpyRet]
  · simp [h.bp]
  · simp [h.bx]
  · simp [h.srcReg]
  · simp [h.dstReg]
  · simp [h.pa]
  · simp [h.count,count]

end Kernel.Proofs.Direct.UserCopy.Boot.Bulk

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.Bulk.test
boundary_direction UserCopy.Boot.Bulk.lookup
boundary_direction UserCopy.Boot.Bulk.physical
boundary_direction UserCopy.Boot.Bulk.size
boundary_direction UserCopy.Boot.Bulk.copyCall
boundary_direction UserCopy.Boot.Bulk.advance
end Kernel.Proofs.Direct.LoaderBoundary.Direction
