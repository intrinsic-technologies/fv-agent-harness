import Kernel.Proofs.UserImageRunPageSites
import Kernel.Proofs.Loop
import Kernel.Proofs.BusMemoryHigh

namespace Kernel.Proofs.Direct.UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

structure Caller (s ret dst d src a : Addr) (x : View) : Prop where
  pc : x.pc = 0x206f90
  sp : x.regs[4] = s+8
  dstArg : x.regs[7] = d
  srcArg : x.regs[6] = a
  dest : BusMemory.High dst d 4096
  source : BusMemory.High src a 4096
  separate : Separate d 4096 a 4096
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret
  backed : ∀ i, i < 4096 →
    (peek x.ram (a + bump i)).isSome ∧ (peek x.ram (d + bump i)).isSome

structure Entered (s dst src : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206fd0
  source : y.regs[0] = src
  dest : y.regs[1] = dst
  index : y.regs[2] = 0
  stack : y.regs[4] = s
  regs : KeepsRegs [0,1,2,4,5] x.regs y.regs
  ram : y.ram = memStore x.ram s x.regs[5]

variable {s ret dst d src a : Addr} {x : View}

theorem high_bits (h : BusMemory.High src a 4096) : (a >>> 32) ≠ 0 := by
  intro he
  have ha := h.lo
  have eq := congrArg BitVec.toNat he
  change a.toNat >>> 32 = 0 at eq
  rw [Nat.shiftRight_eq_div_pow] at eq
  omega

theorem linear (h : BusMemory.High src a 4096) : 0xffff800000000000#64 + a = src := by
  have bound := h.hi
  rw [addr_eq,BitVec.toNat_add,h.offset]
  rw [Nat.mod_eq_of_lt (by simp; omega)]
  rfl

theorem high_test (h : BusMemory.High src a 4096) (af : Bool) :
    condHolds 4#4 (testSpec af (a >>> 32) (a >>> 32)) = false :=
  (Form.test_equal af _).trans (beq_eq_false_iff_ne.mpr (high_bits h))

theorem enter (h : Caller s ret dst d src a x) : Cert 15 x (Entered s dst src x) := by
  have top : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have sp : x.regs[4]-8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have addDst : d + 0xffff800000000000#64 = dst := (BitVec.add_comm ..).trans (linear h.dest)
  apply Cert.atPc h.pc
  image_page_enter [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,
    addDst,linear h.source]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp [Form.xor_self]
  · simp
  · intro j hj free
    simp at free
    obtain ⟨r0,r1,r2,r4,r5⟩ := free
    simp [Ne.symm r0,Ne.symm r1,Ne.symm r2,Ne.symm r4,Ne.symm r5]
  · rfl

end Kernel.Proofs.Direct.UserImage.Page
