import Kernel.Proofs.SysTransitionTokenPayload

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.PageTable Kernel.Spec.Elf Direct.Schedule
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip dst : Addr} {x y z : View} {data : ByteArray}

namespace Token

structure Call (x : View) (dst : Addr) (z : View) : Prop extends Entry z where
  dest : z.regs[6] = dst
  bx : z.regs[3] = stackTF
  stride : z.regs[15] = Schedule.stride 0
  frame : Frame (OutsideCall 0) x.ram z.ram
  saved : ∃ y u, Fresh 0 x y ∧ Handler y 36 0x200cae u ∧ z.regs = u.regs ∧ z.ram = u.ram

theorem Call.ofHandler {u : View} (f : Fresh 0 x y) (h : Handler y 36 0x200cae u)
    (pc : z.pc = 0x200a3e) (proc : z.regs[7] = 0x20d210) (dest : z.regs[6] = dst)
    (regs : z.regs = u.regs) (mem : z.ram = u.ram) : Call x dst z := by
  have sp := (h.keep 4 (by decide) (by decide)).trans f.spAt
  refine ⟨⟨pc,?_,?_,proc⟩,dest,?_,?_,?_,y,u,f,h,regs,mem⟩
  · rw [regs,sp]
  · rw [mem,← sp,h.word]
  · rw [regs,h.keep 3 (by decide) (by decide),f.bx]
  · rw [regs,h.keep 15 (by decide) (by decide),f.stride]
  · rw [mem,h.mem,pushed,f.spAt]
    refine Frame.afterWrite _ _ _ f.frame (by decide) ?_
    intro p hp lo hi
    apply hp.2.1
    change 0x123ff10 ≤ p.toNat at lo
    change p.toNat < 0x123ff10+8 at hi
    unfold Window
    omega

end Token

end Kernel.Proofs.Direct.SlotModel.SysTransition
