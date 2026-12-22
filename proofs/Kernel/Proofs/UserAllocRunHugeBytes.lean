import Kernel.Proofs.UserAllocRunHugeSites
import Kernel.Proofs.UserAllocRunMunmapEntry
import Kernel.Proofs.UserImageRunCapacity

namespace Kernel.Proofs.Direct.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

variable {i : Fin 16} {s ret : Addr} {x y : View}

structure HugeCaller (i : Fin 16) (s ret : Addr) (x : View) extends Header s ret x where
  pc : x.pc = 0x207830
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  lowerStack : 0x1220000 ≤ s.toNat
  size : WordAt x.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*i.val)) (bump (c6iMetalLayout.slotSize i))

theorem HugeCaller.read (h : HugeCaller i s ret x) :
    memLoad (memStore x.ram s x.regs[5]) (0x20d0a0#64 + BitVec.ofNat 64 (8*i.val)) 64 =
      bump (c6iMetalLayout.slotSize i) := by
  rw [read_past _ _ _ _ _ ?_,h.size.read]
  have := h.lowerStack
  have := h.stack.1
  unfold Separate
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

structure Clamped (i : Fin 16) (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x207876
  pages : y.regs[0] = bump (UserImage.hugePages i)
  sp : y.regs[4] = s
  regs : KeepsRegs [0,1,4,5,7] x.regs y.regs
  ram : y.ram = saved s x

theorem huge_extent : ∀ i : Fin 16,
    bump (UserImage.hugePages i) <<< 21 = bump (hugeBytes i) := by decide +kernel

structure HugeReturned (i : Fin 16) (s ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  bytes : y.regs[0] = bump (hugeBytes i)
  regs : KeepsRegs [0,1,4,7] x.regs y.regs
  frame : Frame (fun p => ¬ Window s.toNat 8 p) x.ram y.ram

end Kernel.Proofs.Direct.UserAlloc
