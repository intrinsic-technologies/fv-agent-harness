import Kernel.Proofs.ScheduleRunTrap
import Kernel.Proofs.SlotModelPick
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.SlotModelKernelPlan

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule Schedule.ip20815d
slot_rule Schedule.ip2071d5
slot_rule Schedule.ip2071dc
slot_rule Schedule.ip2071df
slot_rule Schedule.ip2020a0
slot_rule Schedule.ip2020a1
slot_rule Schedule.ip2020a4
slot_rule Schedule.ip2020a5

variable {x : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState}

theorem start (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0) : Cert 7 x (First x) := by
  apply Cert.atPc pc
  refine Cert.call ip20815d 0x2071d5 0x208162 (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  slot_step ip2071d5 with [sp,Direct.Form.signed32]
  slot_step ip2071dc with [sp]
  refine Cert.call ip2071df 0x2020a0 0x2071e4 (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  slot_step ip2020a0 with [sp]
  · slot_guard [sp]
  slot_step ip2020a1 with [sp]
  slot_step ip2020a4 with [sp]
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    by_cases bp : j = 5
    · subst j
      direct_readback [sp]
    · simp [Ne.symm keep.1,Ne.symm keep.2,Ne.symm bp]
  · simp [firstStack]

slot_rule Schedule.first_pick

variable [Kernel.Proofs.NetworkConfig]

theorem first_pick_plan (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (s : KernelState b) (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0)
    (mt : Matches x (view b)) :
    Resume.PlanCost e sig (KernelChecked w e sig) 16 k b (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      ∃ z, (∃ y, First x y ∧ Pick {y with pc := 0x201f30} z) ∧ Matches z (view c)) :=
  followKernel (kernelHandler he) ready s (first_pick pc sp) mt

end Kernel.Proofs.Direct.SlotModel.Schedule
