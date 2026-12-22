import Kernel.Proofs.UserAllocRunHugeGuard
import Kernel.Proofs.UserAllocRunMunmapCalls
import Kernel.Proofs.UserAllocRunMunmapHugeSites

namespace Kernel.Proofs.Direct.UserAlloc.Unmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {x y : View} {i : Fin 16}

structure Check (x : View) (pc c : Addr) (y : View) : Prop where
  pc_eq : y.pc = pc
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[3] = x.regs[7]
  va : y.regs[15] = x.regs[6]
  len : y.regs[14] = x.regs[2]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  bytes : y.regs[1] = c
  err : y.regs[0] = 0xffffffffffffffea
  frame : Frame (fun p => ¬ Window 0x123fee0 16 p) (stack x) y.ram

def WithVa (x : View) (pc c : Addr) (y : View) : Prop :=
  Check x pc c y ∧ y.regs[6] = x.regs[6]

theorem high (h : Limit i x y) :
    Cert 5 y (Check x (if 0x200000000 ≤ x.regs[6].toNat then 0x20baef else 0x20bb31)
      (bump (hugeBytes i))) := by
  apply Cert.atPc h.pc
  alloc_unmap_high [h.va]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.frame⟩
  · simp [base_branch]
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.proc
  · simpa using h.va
  · simpa using h.len
  · simpa using h.r12
  · simpa using h.r13
  · simpa using h.bytes
  · simp

theorem align (h : Check x 0x20baef (bump (hugeBytes i)) y) :
    Cert 4 y (WithVa x (if x.regs[6].toNat % 0x200000 = 0 then 0x20bafc else 0x20bb31)
      (bump (hugeBytes i))) := by
  apply Cert.atPc h.pc_eq
  alloc_unmap_align [h.va,PrepMemory.andImm32,and_value]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.frame⟩,?_⟩
  · simp [align_branch]
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.proc
  · simpa using h.va
  · simpa using h.len
  · simpa using h.r12
  · simpa using h.r13
  · simpa using h.bytes
  · simpa using h.err
  · simp

theorem upper (g : WithVa x 0x20bafc (bump (hugeBytes i)) y) :
    Cert 4 y (WithVa x (if x.regs[6].toNat < 0x200000000 + hugeBytes i then
      0x20bb0e else 0x20bb31) (edge i)) := by
  obtain ⟨h,va⟩ := g
  apply Cert.atPc h.pc_eq
  alloc_unmap_upper [h.bytes,va]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.frame⟩,?_⟩
  · exact upper_branch i x.regs[6]
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.proc
  · simpa using h.va
  · simpa using h.len
  · simpa using h.r12
  · simpa using h.r13
  · simp [edge]
  · simpa using h.err
  · simpa using va

theorem extent (g : WithVa x 0x20bb0e (edge i) y)
    (ok : x.regs[6].toNat < 0x200000000 + hugeBytes i) :
    Cert 3 y (WithVa x (if x.regs[6].toNat + x.regs[2].toNat ≤ 0x200000000 + hugeBytes i
      then 0x20bb16 else 0x20bb31) (edge i - x.regs[6])) := by
  obtain ⟨h,va⟩ := g
  apply Cert.atPc h.pc_eq
  alloc_unmap_extent [h.bytes,va,h.len,UserMap.sub64,UserMap.sub_value]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.frame⟩,?_⟩
  · exact extent_branch ok x.regs[2]
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.proc
  · simpa using h.va
  · simpa using h.len
  · simpa using h.r12
  · simpa using h.r13
  · simp
  · simpa using h.err
  · simpa using va

end Kernel.Proofs.Direct.UserAlloc.Unmap
