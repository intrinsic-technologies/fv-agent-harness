import Kernel.Proofs.TrapLandingSave
import Kernel.Proofs.FsRecoverySlotForms

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRecovery.Form16 (test8 test8_local)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

theorem ip207471 : Site 0x207471 (test8 [] (.sib 4 none 0 (.d8 0x18)) 3) :=
  ⟨SlotModel.FsRecovery.Form16.test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207476 : Site 0x207476 (Form.jcc32 4 0x24) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem user_branch {x : View} (pc : x.pc = 0x207471) (sp : x.regs[4] = 0x123ffc8)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) :
    Cert 2 x (fun y => y.pc = 0x20747c ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip207471 with [test8,sp,user]
  · slot_guard []
  refine Cert.jcc32 ip207476 0x2074a0 0x20747c (by decide +kernel) (by decide)
    (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x123ffe0#64 8 = 0x2b#8 from user]
  rfl

structure Handoff (x y : View) : Prop where
  pc : y.pc = 0x200d00
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = 0x123ff50
  keep : KeepsRegs [4,7] x.regs y.regs
  ram : y.ram = highStack (savedLow x)
  frame : Frame (fun p => ¬Window 0x123ff48 128 p) x.ram y.ram
  ret : memLoad y.ram 0x123ff48 64 = 0x20749b
  vector : memLoad y.ram 0x123ffc8 64 = memLoad x.ram 0x123ffc8 64

theorem Handoff.ofDispatch {x y z : View} (h : Dispatch y z)
    (regs : y.regs = x.regs) (ram : y.ram = x.ram) : Handoff x z := by
  refine ⟨h.pc,h.sp,h.arg,regs ▸ h.keep,?_,ram ▸ h.frame,h.ret,h.vector.trans ?_⟩
  · rw [h.ram]
    simp only [highStack,savedLow,View.put,lowStack,regs,ram]
  · rw [ram]

theorem branch_dispatch {x : View} (pc : x.pc = 0x207471) (sp : x.regs[4] = 0x123ffc8)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) : Cert 19 x (Handoff x) := by
  apply (user_branch pc sp user).bind (m := 17)
  rintro y ⟨ip,regs,ram⟩
  exact (call_dispatch ip (by rw [regs,sp])).weaken fun _ h =>
    Handoff.ofDispatch h regs ram

end Kernel.Proofs.Direct.SlotModel.TrapLanding
