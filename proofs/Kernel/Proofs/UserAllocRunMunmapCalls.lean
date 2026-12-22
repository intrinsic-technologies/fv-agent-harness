import Kernel.Proofs.UserAllocRunMunmapBody
import Kernel.Proofs.UserAllocRunHugeBytes
import Kernel.Proofs.UserAllocRunRound
import Kernel.Proofs.UserAllocRunMasks

namespace Kernel.Proofs.Direct.UserAlloc.Unmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x y z : View} {i : Fin 16}

structure Call (x : View) (pc ret len : Addr) (y : View) : Prop where
  pc_eq : y.pc = pc
  sp : y.regs[4] = 0x123fee8
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = x.regs[7]
  va : y.regs[6] = x.regs[6]
  size : y.regs[2] = len
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  ra : memLoad y.ram 0x123fee8 64 = ret
  frame : Frame (fun p => ¬ Window 0x123fee0 16 p) (stack x) y.ram

theorem call_frame (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window 0x123fee0 16 p) m (memStore m 0x123fee8 v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl m) (by decide) ?_
  simp [Window]
  intros
  omega

def called (x : View) := memStore (stack x) 0x123fee8 0x20badc#64

theorem layout_call (h : UserMap.LayoutWords x.ram) : UserMap.LayoutWords (called x) := by
  apply h.frame
  unfold UserMap.layoutArea
  direct_frame [called,stack]

structure Query (i : Fin 16) (x y : View) : Prop where
  caller : HugeCaller i 0x123fee0 0x20badc y
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[3] = x.regs[7]
  va : y.regs[15] = x.regs[6]
  len : y.regs[14] = x.regs[2]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  ram : y.ram = called x

structure Limit (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20badc
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[3] = x.regs[7]
  va : y.regs[15] = x.regs[6]
  len : y.regs[14] = x.regs[2]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  bytes : y.regs[0] = bump (hugeBytes i)
  frame : Frame (fun p => ¬ Window 0x123fee0 16 p) (stack x) y.ram

end Kernel.Proofs.Direct.UserAlloc.Unmap
