import Kernel.Proofs.NanoTimeSysEntry

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Words (s ret : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m (s+32) 64 = x.regs[3]
  r14 : memLoad m (s+40) 64 = x.regs[14]
  r15 : memLoad m (s+48) 64 = x.regs[15]
  bp : memLoad m (s+56) 64 = x.regs[5]
  fetch : memLoad m (s+64) 64 = ret

variable {s ret : Addr} {x y : View} {m n : Ram}

theorem saved_words (stack : Stack s) (fetch : memLoad x.ram (s+64) 64 = ret) :
    Words s ret x (saved s x) := by
  have hi := stack.hi
  have a : (s+32).toNat = s.toNat + 32 := addr_sum s 32 (by omega)
  have b : (s+40).toNat = s.toNat + 40 := addr_sum s 40 (by omega)
  have c : (s+48).toNat = s.toNat + 48 := addr_sum s 48 (by omega)
  have d : (s+56).toNat = s.toNat + 56 := addr_sum s 56 (by omega)
  have e : (s+64).toNat = s.toNat + 64 := addr_sum s 64 (by omega)
  constructor <;> simp only [saved] <;>
    simp (disch := unfold Separate; omega) only [read_past,word64_at,fetch]

theorem Words.frame (w : Words s ret x m) (stack : Stack s)
    (f : Frame (Window (s.toNat+32) 40) m n) : Words s ret x n := by
  have rd (k : Nat) (lo : 32 ≤ k) (hi : k ≤ 64) :
      memLoad n (s+BitVec.ofNat 64 k) 64 = memLoad m (s+BitVec.ofNat 64 k) 64 := by
    apply f.load
    have := stack.hi
    exact Inside.plus (by omega) stack.area.2.1 fun _ l u => ⟨by omega,by omega⟩
  exact ⟨(rd 32 (by decide) (by decide)).trans w.bx,
    (rd 40 (by decide) (by decide)).trans w.r14,(rd 48 (by decide) (by decide)).trans w.r15,
    (rd 56 (by decide) (by decide)).trans w.bp,(rd 64 (by decide) (by decide)).trans w.fetch⟩

structure Returned (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+72
  ax : z.regs[0] = y.regs[0]
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  ram : z.ram = y.ram

theorem Stack.read (h : Stack s) (k : Nat) (hi : k+8 ≤ 72) :
    Inside Inputs (s+BitVec.ofNat 64 k) 8 := (h.area.sub k 8 hi).mono fun _ => .inl

theorem restore (stack : Stack s) (low : ret.toNat < 2^30)
    (pc : y.pc = 0x206e46) (sp : y.regs[4] = s+8)
    (r12 : y.regs[12] = x.regs[12]) (r13 : y.regs[13] = x.regs[13])
    (w : Words s ret x y.ram) : Cert 6 y (Returned s ret x y) := by
  apply Cert.atPc pc
  reg_step ip206e46 with [Form.add8,sp,BitVec.add_assoc]
  reg_step ip206e4a with [Form.pop,shortReg,BitVec.add_assoc]
  · exact stack.read 32 (by decide)
  reg_step ip206e4b with [BitVec.add_assoc]
  · exact stack.read 40 (by decide)
  reg_step ip206e4d with [BitVec.add_assoc]
  · exact stack.read 48 (by decide)
  reg_step ip206e4f with [Form.pop,shortReg,BitVec.add_assoc]
  · exact stack.read 56 (by decide)
  refine Cert.retTo ip206e50 ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,BitVec.add_assoc] using stack.read 64 (by decide)
  · simpa [View.sp,View.reg,BitVec.add_assoc] using w.fetch
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · simpa [View.put] using w.bx
  · simpa [View.put] using w.bp
  · simpa [View.put] using r12
  · simpa [View.put] using r13
  · simpa [View.put] using w.r14
  · simpa [View.put] using w.r15

end Kernel.Proofs.Direct.NanoTime.Sys
