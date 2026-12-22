import Kernel.Proofs.ScheduleRunSave
import Kernel.Proofs.ScheduleRunTrap
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

slot_rule Schedule.ip2020b0
slot_rule Schedule.ip2020b1
slot_rule Schedule.ip2020b4
slot_rule Schedule.ip2020b6
slot_rule Schedule.ip2020c0
slot_rule Schedule.ip2020c4
slot_rule Schedule.ip2020cc
slot_rule Schedule.ip2020cf
slot_rule Schedule.ip2020d3
slot_rule Schedule.ip2020d5
slot_rule Schedule.ip2020d6
slot_rule Schedule.ip2071e4
slot_rule Schedule.ip2070b7
slot_rule Schedule.ip2070ba
slot_rule Schedule.ip2070bd
slot_rule Schedule.ip2070c3

theorem procTF_inside (i : Fin 16) : Inside Workspace (procTF i) 176 := by
  unfold Inside
  rw [procTF_nat]
  refine ⟨by omega,by omega,fun p lo hi => .inl ?_⟩
  omega

variable {x : View} {i : Fin 16}

theorem save_entry (pc : x.pc = 0x2020b0) (sp : x.regs[4] = 0x123ff18)
    (src : x.regs[6] = stackTF) (dst : x.regs[7] = procAddr i) :
    Cert 4 x (Saving i x 0) := by
  apply Cert.atPc pc
  slot_step ip2020b0 with [sp]
  · slot_guard [sp]
  slot_step ip2020b1 with [sp]
  slot_step ip2020b4 with [sp]
  slot_step ip2020b6 with [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [bump]
  · simp
  · simp [src]
  · simp [dst]
  · intro j hj free
    simp at free
    obtain ⟨a,_,b,c⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c]
  · exact Copied.empty _ _ _

slot_rule Schedule.save_cycle
slot_rule Schedule.save_exit
slot_rule Schedule.proc_save_tf
slot_rule Schedule.trap_exit
slot_rule Schedule.first_iret
slot_rule Schedule.trap_sysret

end Kernel.Proofs.Direct.SlotModel.Schedule
