import Kernel.Proofs.UserCopyRunAccess
import Kernel.Proofs.UserCopyRunSlotSites

namespace Kernel.Proofs.Direct.UserCopy.Access
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

structure Tail (i : Fin 16) (s ret : Addr) (x y : View) : Prop where
  pc : y.pc = 0x207d00
  sp : y.regs[4] = s+8
  fetch : memLoad y.ram (s+8) 64 = ret
  slot : y.regs[7] = bump i.val
  va : y.regs[6] = x.regs[6]
  upper : y.regs[2] = x.regs[6]+x.regs[2]
  write : y.regs[1] = x.regs[1]
  regs : KeepsRegs [0,2,7] x.regs y.regs
  frame : Frame (fun p => ¬ Window s.toNat 8 p) x.ram y.ram

theorem tail {i : Fin 16} {s ret : Addr} {x : View} (h : Caller s ret x)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (ne : x.regs[2] ≠ 0)
    (fit : x.regs[6].toNat+x.regs[2].toNat < 2^64) : Cert 13 x (Tail i s ret x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => .inl
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have nz : x.regs[2] ≠ 0#64 := ne
  have good : x.regs[2].toNat + x.regs[6].toNat < 2^64 := by omega
  apply Cert.atPc h.pc
  access_entry [off]
  simp [test,nz]
  access_wrap [off]
  simp only [carry,decide_eq_true good,ite_true]
  access_slot [proc,UserMap.sub64,Form.sub_value,UserMap.imul32Imm32,Form.mul_value,
    UserMap.proc_slot32]
  apply Cert.done
  refine ⟨rfl,?_,h.read,?_,?_,?_,?_,?_,h.frame⟩
  · simp
  · simp
  · simp
  · simp
    exact BitVec.add_comm _ _
  · simp
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j; simp [word64_at]
  by_cases sp : j = 4
  · subst j; simp [h.sp]
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2,Ne.symm bp,Ne.symm sp]

end Kernel.Proofs.Direct.UserCopy.Access
