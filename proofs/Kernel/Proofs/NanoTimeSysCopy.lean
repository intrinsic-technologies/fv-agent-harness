import Kernel.Proofs.NanoTimeSysStore

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure AtCopy (s : Addr) (x : View) (tick : Addr) (z : View) : Prop where
  pc : z.pc = 0x205b90
  sp : z.regs[4] = s
  di : z.regs[7] = x.regs[7]
  si : z.regs[6] = x.regs[2]
  dx : z.regs[2] = s+16
  cx : z.regs[1] = 16
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  ram : z.ram = copyRam s x tick

variable {s tick ret : Addr} {x y : View}

theorem call_copy (stack : Stack s) (h : Adjusted s x tick y) :
    Cert 5 y (AtCopy s x tick) := by
  have off : y.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  apply Cert.atPc h.pc
  reg_step ip206e32 with [h.bp,BitVec.add_assoc]
  direct_step ip206e36
  direct_step ip206e3b
  direct_step ip206e3e
  direct_call ip206e41 to 0x205b90 return 0x206e46
  · rw [off]; exact stack.low
  apply Cert.done
  simp only [off,h.ram]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simpa using h.r14
  · simpa using h.bx
  · simp
  · simp
  · simpa using h.r12
  · simpa using h.r13

theorem AtCopy.fetch (h : AtCopy s x tick y) : memLoad y.ram s 64 = 0x206e46 := by
  rw [h.ram,copyRam,word64_at]
  rfl

theorem AtCopy.source (h : AtCopy s x tick y) (stack : Stack s) :
    WordAt y.ram (s+16) (secondsField x tick) ∧ WordAt y.ram (s+24) (nsec x tick) := by
  rw [h.ram]
  exact timespec stack x tick

theorem AtCopy.words (h : AtCopy s x tick y) (stack : Stack s)
    (fetch : memLoad x.ram (s+64) 64 = ret) : Words s ret x y.ram := by
  rw [h.ram]
  exact copy_words stack fetch tick

theorem AtCopy.frame (h : AtCopy s x tick y) (stack : Stack s) :
    Frame (fun p => ¬ Window s.toNat 64 p) x.ram y.ram := by
  rw [h.ram]
  exact copy_frame stack x tick

end Kernel.Proofs.Direct.NanoTime.Sys
