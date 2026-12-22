import Kernel.Proofs.PagingExit

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Kernel.Spec.PageTable
variable {x y : View} {w : InitialWorld} {m : Ram} {b c : PlatformState}

structure Actual (x : View) (c : PlatformState) : Prop where
  pc : c.cpu.RIP = 0x208025
  sp : c.cpu.GPR[4] = 0x123ffe0
  bx : c.cpu.GPR[3] = x.regs[3]
  bp : c.cpu.GPR[5] = x.regs[5]
  keep : upper x.regs c.cpu.GPR
  flags : c.cpu.RFLAGS = (addSpec 0x123ffc0#64 8#64).2.store x.flags
  tables : Tables c.cpu.external
  frame : Frame (fun a => Inputs a ∧ intact a) x.ram c.cpu.external

theorem Post.actual (h : Post x y) (v : Matches y (view c)) : Actual x c := by
  have r : c.cpu.GPR = y.regs := v.regs
  exact ⟨v.pc.trans h.pc,by rw [r,h.sp],by rw [r,h.bx],by rw [r,h.bp],
    by rw [r]; exact h.keep,v.flags.trans h.flags,
    h.tables.frame (v.mem.mono fun _ ha => .inr (.inr (.inr (.inl ha)))),
    (h.frame.mono fun _ ha => ha.2).trans (v.mem.mono fun _ ha => ha.1)⟩

end Kernel.Proofs.Direct.Paging
