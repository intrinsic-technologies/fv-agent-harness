import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.ProcessExit
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip201d6f : Site 0x201d6f (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201d71 : Site 0x201d71 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201d72 : Site 0x201d72 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessExit

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessExit.ip201d6f
slot_rule ProcessExit.ip201d71
slot_rule ProcessExit.ip201d72

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {x y : View}

theorem exit_suffix (pc : x.pc = 0x201d6f) (sp : x.regs[4] = 0x123ff10)
    (back : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 3 x (fun y => y.pc = 0x200cae ∧ y.regs[4] = 0x123ff20 ∧
      KeepsRegs [0,4,5] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip201d6f with []
  slot_step ip201d71 with [sp]
  · slot_guard [sp]
  refine Cert.retTo ip201d72 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using back
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem exit_dispatch_tail (reply : SysTransition.Reply i y)
    (dead : memLoad y.ram (SysTransition.stateCell i) 32 ≠ 1)
    (outer : memLoad y.ram 0x123ff48 64 = 0x2070b2) :
    Cert 9 y (fun z => SysTransition.AtSchedule z ∧ z.ram = y.ram) := by
  have start := SysTransition.check_runnable reply
  rw [ite_eq_right dead] at start
  exact start.bind (m := 7) fun _ t => SysTransition.unwind ⟨t.ip,t.sp,t.bx,t.mem⟩ outer

theorem exit_return (pc : x.pc = 0x201d6f) (sp : x.regs[4] = 0x123ff10)
    (bx : x.regs[3] = Direct.Schedule.stackTF) (stride : x.regs[15] = SlotModel.Schedule.stride i)
    (back : memLoad x.ram 0x123ff18 64 = 0x200cae) (outer : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (dead : memLoad x.ram (SysTransition.stateCell i) 32 ≠ 1) :
    Cert 12 x (fun z => SysTransition.AtSchedule z ∧ z.ram = x.ram) := by
  refine (exit_suffix pc sp back).bind (m := 9) fun y ⟨ypc,ysp,keep,ram⟩ => ?_
  have reply : SysTransition.Reply i y :=
    ⟨ypc,ysp,(keep 3 (by decide) (by decide)).trans bx,(keep 15 (by decide) (by decide)).trans stride⟩
  apply (exit_dispatch_tail reply (by rw [ram]; exact dead) (by rw [ram]; exact outer)).weaken
  rintro z ⟨sch,zr⟩
  exact ⟨sch,zr.trans ram⟩

end Kernel.Proofs.Direct.SlotModel.ProcessExit
