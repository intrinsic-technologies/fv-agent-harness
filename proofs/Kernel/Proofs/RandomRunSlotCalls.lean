import Kernel.Proofs.RandomRunSlotBytes
import Kernel.Proofs.RandomRunInvoke

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Kernel.Proofs.Direct.RandomRun (AccessCall clamp testEQ GenerationStart CopyCall Invoked)
variable {x : View}

macro "random_slot_call " site:term:max " to " target:term:max " return " ret:term:max : tactic =>
  `(tactic| (refine Cert.call $site $target $ret (by decide +kernel) (by decide) (by decide) rfl ?_ ?_
             all_goals try direct_normalize))

slot_rule RandomRun.ip206bcd
slot_rule RandomRun.ip206bd1
slot_rule RandomRun.ip206bd4
slot_rule RandomRun.ip206bd7
slot_rule RandomRun.ip206bda
slot_rule RandomRun.ip206be1
slot_rule RandomRun.ip206be6
slot_rule RandomRun.ip206bea
slot_rule RandomRun.ip206bed
slot_rule RandomRun.ip206bf2
slot_rule RandomRun.ip206bf7
slot_rule RandomRun.ip206bfa
slot_rule RandomRun.ip206c01
slot_rule RandomRun.ip206c04
slot_rule RandomRun.ip206c0a
slot_rule RandomRun.ip206c0e
slot_rule RandomRun.ip206c11
slot_rule RandomRun.ip206c35
slot_rule RandomRun.ip206c38
slot_rule RandomRun.ip206c3b
slot_rule RandomRun.ip206c42
slot_rule RandomRun.ip206c45
slot_rule RandomRun.ip206c7b
slot_rule RandomRun.ip206c82
slot_rule RandomRun.ip206c86
slot_rule RandomRun.ip206c8d
slot_rule RandomRun.ip206c91
slot_rule RandomRun.afterAccess
slot_rule RandomRun.copyResult
slot_rule RandomRun.leave

theorem accessCall (pc : x.pc = 0x206bcd) (sp : x.regs[4] = 0x123fee8) :
    Cert 10 x (AccessCall x) := by
  apply Cert.atPc pc
  slot_step ip206bcd with [sp]
  random_slot_short ip206bd1
  random_slot_short ip206bd4
  random_slot_short ip206bd7
  slot_step ip206bda with [sp]
  random_slot_short ip206be1
  slot_step ip206be6 with [sp]
  random_slot_short ip206bea
  random_slot_short ip206bed
  random_slot_call ip206bf2 to 0x205890 return 0x206bf7
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
    exact clamp _
  · simp
  · simp
  · simp
  · simp
  · simp
    exact clamp _
  · rfl

theorem checkLength (pc : x.pc = 0x206c0a) (bp : x.regs[5] = 0x123ff10) :
    Cert 3 x (GenerationStart x) := by
  apply Cert.atPc pc
  slot_step ip206c0a with [bp]
  · slot_guard [bp]
  slot_step ip206c0e with [bp]
  random_slot_jcc ip206c11 to 0x206c7b else 0x206c13
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  simp [testEQ]

theorem copyCall (pc : x.pc = 0x206ce1) (sp : x.regs[4] = 0x123fea0) :
    Cert 4 x (CopyCall x) := by
  apply Cert.atPc pc
  random_slot_short ip206ce1
  random_slot_short ip206ce6
  random_slot_short ip206ce9
  random_slot_call ip206cec to 0x205b90 return 0x206cf1
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [sp]

theorem invokeData (pc : x.pc = 0x206c35) (sp : x.regs[4] = 0x123fea0)
    (ptr : x.regs[12] = 0x123fea0) :
    Cert 5 x (fun y => Invoked x 0x206c4a x.regs[14] y ∧ y.regs[14] = x.regs[14]+1) := by
  apply Cert.atPc pc
  random_slot_short ip206c35
  slot_step ip206c38 with [sp]
  refine Cert.store64Rip ip206c3b 0x629960 0x206c42 (by decide +kernel) (by decide) rfl ?_ ?_
  all_goals try direct_wide
  · slot_guard [sp]
  random_slot_short ip206c42
  random_slot_call ip206c45 to 0x2068c0 return 0x206c4a
  · slot_guard [sp]
  apply Cert.done
  refine ⟨⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [sp,ptr,word64_at]

theorem invokeKey (pc : x.pc = 0x206c7b) (sp : x.regs[4] = 0x123fea0)
    (bp : x.regs[5] = 0x123ff10) :
    Cert 5 x (Invoked x 0x206c96 (memLoad x.ram 0x629960 64)) := by
  apply Cert.atPc pc
  refine Cert.load64Rip ip206c7b 0x629960 0x206c82 (by decide +kernel) (by decide) rfl ?_ ?_
  all_goals try direct_wide
  · slot_guard [sp,bp]
  slot_step ip206c82 with [sp,bp]
  refine Cert.store64Rip ip206c86 0x629960 0x206c8d (by decide +kernel) (by decide) rfl ?_ ?_
  all_goals try direct_wide
  · slot_guard [sp,bp]
  slot_step ip206c8d with [sp,bp]
  random_slot_call ip206c91 to 0x2068c0 return 0x206c96
  · slot_guard [sp,bp]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,word64_at]

end Kernel.Proofs.Direct.SlotModel.RandomRun
