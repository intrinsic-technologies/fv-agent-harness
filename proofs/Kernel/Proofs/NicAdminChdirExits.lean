import Kernel.Proofs.NicAdminChdirEnter

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

structure ChdirUnwind (rs : Direct.ProcessRun.Regs) (y : View) : Prop where
  pc : y.pc = 0x204d4f
  sp : y.regs[4] = 0x123ff00
  bx : memLoad y.ram 0x123ff08 64 = rs[3]
  bp : memLoad y.ram 0x123ff10 64 = rs[5]
  ret : memLoad y.ram 0x123ff18 64 = 0x200cae

structure ChdirReturned (rs : Direct.ProcessRun.Regs) (y z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = rs[3]
  bp : z.regs[5] = rs[5]
  keep : KeepsRegs [3,4,5] y.regs z.regs
  ram : z.ram = y.ram

theorem chdirUnwind {rs : Direct.ProcessRun.Regs} {y : View} (h : ChdirUnwind rs y) :
    SysTransition.History.Safe.Proof 4 y (ChdirReturned rs y) := by
  have sp := h.sp
  have bx := h.bx
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d4f rfl sameMx) with
    [sp,Direct.Form.add8]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d53 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d54 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip204d55 rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact h.ret | simpa [sp] using h.ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  all_goals (try simp)
  all_goals (first | exact bx | exact bp | skip)
  intro t ht kt
  simp at kt
  obtain ⟨h3,h4,h5⟩ := kt
  simp [Ne.symm h3,Ne.symm h4,Ne.symm h5]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
