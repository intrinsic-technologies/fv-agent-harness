import Kernel.Proofs.BranchJump
import Kernel.Proofs.ScheduleRunStart

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip2020a5 : Site 0x2020a5 (Form.jmp32 0xfffffe86) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2071e4 : Site 0x2071e4 (Form.jmp32 0xfffffece) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2070b7 : Site 0x2070b7 (Form.move 0x48 0xe7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip2070ba : Site 0x2070ba (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2070bd : Site 0x2070bd (Form.jcc32 5 0x99) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2070c3 : Site 0x2070c3 (Form.jmp32 0) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

variable {x : View}

theorem first_pick (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0) :
    Cert 16 x (fun z => ∃ y, First x y ∧ Pick {y with pc := 0x201f30} z) := by
  refine (start pc sp).bind (m := 9) fun y h => ?_
  refine Cert.jump ip2020a5 0x201f30 (by decide +kernel) (by decide) h.pc ?_
  have pick := call_pick (x := {y with pc := 0x201f30}) rfl h.sp h.arg
  refine pick.weaken ?_
  exact fun _ p => ⟨y,h,p⟩

structure Routed (x : View) (ip : Addr) (y : View) : Prop where
  pc : y.pc = ip
  regs : y.regs = x.put 7 x.regs[4]
  ram : y.ram = x.ram

theorem test_ne (af : Bool) (v : Addr) :
    condHolds 5#4 (testSpec af v v) = !(v == 0#64) := by
  change (!(v &&& v == 0#64)) = _
  rw [BitVec.and_self]

theorem trap_exit (pc : x.pc = 0x2070b7) :
    Cert 3 x (Routed x (if x.regs[0] = 0 then 0x2070c3 else 0x20715c)) := by
  apply Cert.atPc pc
  direct_step ip2070b7
  refine Cert.issue ip2070ba rfl trivial fun q => ?_
  direct_regs [test_ne]
  refine Cert.jcc32 ip2070bd 0x20715c 0x2070c3 (by decide +kernel) (by decide)
    (by decide) (by rfl) ?_
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  simp [test_ne]

theorem first_iret (pc : x.pc = 0x2071e4) (mode : x.regs[0] ≠ 0) :
    Cert 4 x (Routed x 0x20715c) := by
  refine Cert.jump ip2071e4 0x2070b7 (by decide +kernel) (by decide) pc ?_
  have h := trap_exit (x := {x with pc := 0x2070b7}) rfl
  rw [ite_eq_right mode] at h
  refine h.weaken ?_
  exact fun _ p => ⟨p.pc,p.regs,p.ram⟩

theorem trap_sysret (pc : x.pc = 0x2070b7) (mode : x.regs[0] = 0) :
    Cert 4 x (Routed x 0x2070c8) := by
  have h := trap_exit pc
  rw [ite_eq_left mode] at h
  refine h.bind (m := 1) fun y q => ?_
  refine Cert.jump ip2070c3 0x2070c8 (by decide +kernel) (by decide) q.pc ?_
  exact .done ⟨rfl,q.regs,q.ram⟩

end Kernel.Proofs.Direct.Schedule
