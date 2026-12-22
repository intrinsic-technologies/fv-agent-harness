import Kernel.Proofs.RoleLoaderMode
import Kernel.Proofs.RoleLoaderReset
import Kernel.Proofs.UserAllocRunBounds

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Returned (x z : View) : Prop where
  pc : z.pc = 0x2016c0
  sp : z.regs[4] = 0x123ff50
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  success : z.regs[0] = 0

def TailKeep (i : Fin 16) (p : Addr) :=
  ¬ Window ((proc i).toNat + 716) 4 p ∧ ¬ Window ((proc i).toNat + 744) 16 p

variable {i : Fin 16} {x y z t : View} {entry sp endVa : Addr} {pid : BitVec 32}

theorem ModeReady.bound (h : ModeReady i entry sp y z) (info : y.regs[15] = 0x123ff50)
    (read : memLoad y.ram 0x123ff58 64 = endVa) :
    Inside Inputs (z.regs[15]+8) 8 ∧ memLoad z.ram (z.regs[15]+8) 64 = endVa := by
  have pos : z.regs[15]+8 = 0x123ff58 := by rw [h.regs 15 (by decide) (by decide),info]; rfl
  rw [pos]
  refine ⟨by direct_bounds,(h.frame.load ?_).trans read⟩
  have := proc_nat i
  refine ⟨by decide,by decide,?_⟩
  intro p a b
  simp only [BitVec.reduceToNat] at a b
  unfold Window
  omega

theorem tail_frame (mode : ModeReady i entry sp y z) (written : Written i endVa z t) :
    Frame (TailKeep i) y.ram t.ram := by
  rw [written.mem]
  exact (mode.frame.mono (fun _ hp => hp.1)).trans
    ((setBreak_frame _ _ _).mono fun _ hp => hp.2)

def OutsideTail (i : Fin 16) (p : Addr) : Prop :=
  OutsideReset 0x123fef0 i p ∧ ¬ Window ((proc i).toNat + 744) 16 p

structure BootTail (i : Fin 16) (entry sp : Addr) (x y z : View) : Prop where
  returned : Returned x z
  context : Context z.ram i entry sp
  brk : UserAlloc.BrkBounds z.ram i
  frame : Frame (OutsideTail i) y.ram z.ram

end Kernel.Proofs.Direct.RoleLoader
