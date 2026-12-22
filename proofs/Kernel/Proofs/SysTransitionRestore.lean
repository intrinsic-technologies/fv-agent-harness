import Kernel.Proofs.SysTransitionValidate
import Kernel.Proofs.SysTransitionLoadSites
import Kernel.Proofs.SlotModelReturn
import Kernel.Proofs.UserAllocRunSlotCount

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs
open Kernel.Proofs.Direct.SlotModel.Schedule (AtFrame userIP userSP)
open Kernel.Proofs.Direct.SysTransition (sanitize)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip207106 : Site 0x207106 (Direct.UserAlloc.and64Imm32 0x49 0xe3 0xffff8cff) :=
  ⟨UserAlloc.and64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

abbrev userFlags (m : Ram) := memLoad m 0x123ffe8 64

structure FastUpper (m : Ram) (r : Vector Addr 32) : Prop where
  r15 : r[15] = memLoad m 0x123ff50 64
  r14 : r[14] = memLoad m 0x123ff58 64
  r13 : r[13] = memLoad m 0x123ff60 64
  r12 : r[12] = memLoad m 0x123ff68 64
  r11 : r[11] = sanitize (userFlags m)
  r10 : r[10] = memLoad m 0x123ff78 64
  r9 : r[9] = memLoad m 0x123ff80 64
  r8 : r[8] = memLoad m 0x123ff88 64
  r1 : r[1] = userIP m

structure FastRegs (m : Ram) (r : Vector Addr 32) : Prop extends FastUpper m r where
  r5 : r[5] = memLoad m 0x123ff90 64
  r7 : r[7] = memLoad m 0x123ff98 64
  r6 : r[6] = memLoad m 0x123ffa0 64
  r2 : r[2] = memLoad m 0x123ffa8 64
  r3 : r[3] = memLoad m 0x123ffb8 64
  r0 : r[0] = memLoad m 0x123ffc0 64
  r4 : r[4] = userSP m

structure Prepared (m : Ram) (y : View) : Prop where
  ready : ReturnView y (userFlags m)
  regs : FastRegs m y.regs
  ram : y.ram = m

variable {x : View} {m : Ram}

theorem mask_flags (h : AtFrame m 0x2070fe x) (rcx : x.regs[1] = userIP m) :
    Cert 3 x (fun y => AtFrame m 0x207111 y ∧ y.regs[1] = userIP m ∧
      y.regs[11] = sanitize (userFlags m)) := by
  apply Cert.atPc h.pc
  slot_step ip2070fe with [h.sp,h.ram]
  · slot_guard [h.sp]
  slot_step ip207106 with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  slot_step ip20710d with []
  apply Cert.done
  refine ⟨⟨rfl,?_,rfl⟩,?_,?_⟩
  · simp [h.sp]
  · simp [rcx]
  · simp [sanitize,userFlags]

theorem restore_high (h : AtFrame m 0x207111 x) (rcx : x.regs[1] = userIP m)
    (r11 : x.regs[11] = sanitize (userFlags m)) :
    Cert 7 x (fun y => AtFrame m 0x207133 y ∧ FastUpper m y.regs) := by
  apply Cert.atPc h.pc
  slot_step ip207111 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207115 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20711a with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20711f with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207124 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207129 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20712e with [h.sp]
  · slot_guard [h.sp]
  apply Cert.done
  refine ⟨⟨rfl,?_,h.ram⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp [h.ram,h.sp,rcx,r11]

theorem restore_low (h : AtFrame m 0x207133 x) (a : FastUpper m x.regs) :
    Cert 7 x (fun y => y.pc = 0x207159 ∧ FastRegs m y.regs ∧ y.ram = m) := by
  apply Cert.atPc h.pc
  slot_step ip207133 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207138 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20713d with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207142 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207147 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20714c with [h.sp]
  · slot_guard [h.sp]
  slot_step ip207151 with [h.sp]
  · slot_guard [h.sp]
  apply Cert.done
  refine ⟨rfl,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,h.ram⟩
  all_goals simp [h.ram,a.r15,a.r14,a.r13,a.r12,a.r11,a.r10,a.r9,a.r8,a.r1,userSP]

theorem prepare_sysret (pc : x.pc = 0x2070c8) (tf : x.regs[7] = 0x123ff50)
    (ok : ValidReturn x.ram) : Cert 26 x (Prepared x.ram) := by
  refine (validate_sysret pc tf ok).bind (m := 17) fun _ v => ?_
  refine (mask_flags v.1 v.2).bind (m := 14) fun _ q => ?_
  refine (restore_high q.1 q.2.1 q.2.2).bind (m := 7) fun _ u => ?_
  refine (restore_low u.1 u.2).weaken fun _ p => ?_
  exact ⟨⟨p.1,by rw [p.2.1.r1]; exact ok.2.2,p.2.1.r11⟩,p.2.1,p.2.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
