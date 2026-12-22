import Kernel.Proofs.SlotModel
import Kernel.Proofs.ScheduleRunStart

namespace Kernel.Proofs.Direct.SlotModel
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule Schedule.ip201f30
slot_rule Schedule.ip201f31
slot_rule Schedule.ip201f34
slot_rule Schedule.ip201f36
slot_rule Schedule.ip201f38
slot_rule Schedule.ip201f3a
slot_rule Schedule.ip201f3b
slot_rule Schedule.ip201f3e

namespace Schedule

theorem call_pick {x : View} (pc : x.pc = 0x201f30) (sp : x.regs[4] = 0x123ff48)
    (tf : x.regs[7] = 0x123ff50) : Cert 8 x (Direct.Schedule.Pick x) := by
  apply Cert.atPc pc
  slot_step ip201f30 with [sp]
  · slot_guard [sp]
  slot_step ip201f31 with [sp]
  slot_step ip201f34 with [sp]
  · slot_guard [sp]
  slot_step ip201f36 with [sp]
  · slot_guard [sp]
  slot_step ip201f38 with [sp]
  · slot_guard [sp]
  slot_step ip201f3a with [sp]
  · slot_guard [sp]
  slot_step ip201f3b with [sp]
  refine Cert.call ip201f3e 0x208510 0x201f43 (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl,?_⟩
  · simp [tf]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · simp [Direct.Schedule.pickStack]

end Schedule
end Kernel.Proofs.Direct.SlotModel
