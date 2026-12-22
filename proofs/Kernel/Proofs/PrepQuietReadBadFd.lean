import Kernel.Proofs.PrepQuietReadStack
import Kernel.Proofs.PrepQuietReadExtra

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf above)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View}

theorem bad_tail (pc : x.pc = 0x202551) :
    Cert 4 x (fun y => y.pc = 0x202686 ∧ y.regs[4] = x.regs[4] ∧
      y.regs[0] = x.regs[0] ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202551 with []
  slot_step ip202553 with [PrepCert.Form.testBytesX]
  refine Cert.jcc ip202556 0x202579 0x202558 (by decide) rfl (by decide) rfl ?_
  have zero (af : Bool) : condHolds 5 (testSpec af 0#8 0#8) = false := rfl
  simp only [StatusFlags.ofRFLAGS_store,zero,Bool.false_eq_true,ite_false]
  refine Cert.jump ip202558 0x202686 (by decide) (by decide) rfl ?_
  refine .done ⟨rfl,?_,?_,rfl⟩ <;> simp

theorem reject (h : Caller s ret x) (pc : y.pc = 0x202551)
    (sp : y.regs[4] = s) (ax : y.regs[0] = ebadf) (mem : y.ram = spill s x) :
    Cert 12 y (fun z => Returned s ret ebadf x z ∧ z.ram = spill s x) := by
  refine Cert.bind (m := 8) (bad_tail pc) ?_
  rintro u ⟨ip,stack,result,ram⟩
  have words : Direct.UserCopy.Words (s+8) ret x u.ram := by rw [ram,mem]; exact h.words
  refine (finish h ip (stack.trans sp) words).weaken ?_
  rintro z ⟨back,eq⟩
  rw [result,ax] at back
  exact ⟨back,eq.trans (ram.trans mem)⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
