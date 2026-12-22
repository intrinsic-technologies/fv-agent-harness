import Kernel.Proofs.ProcessRunStores
import Kernel.Proofs.ScheduleRunRoundPass

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_load field_nat RoleStep ProcStore)
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {b c : PlatformState} {o : StepObs} {v : Fin 16} {x : View}

theorem wake_free (v : Fin 16) :
    Avoids Registry.fileBytes (Write.store (fieldAddr v 688) 1#32).journal := by
  have := field_nat v (off := 688) (by decide)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · rintro p hit (⟨i,h⟩ | h)
    · unfold Window at hit h
      by_cases eq : i.val = v.val <;> omega
    · unfold Window at hit
      omega

theorem wake_role (blocked : stateWord b.cpu.external v = 2)
    (fr : Frame Inputs (memStore b.cpu.external (fieldAddr v 688) 1#32) c.cpu.external) :
    RoleStep b c := by
  have stored : ProcStore b c v 688 1#32 :=
    fr.mono fun _ hp => .inl (Direct.ProcessRun.role_workspace hp)
  exact RoleStep.reschedule stored (.inr (UInt32.toBitVec_inj.mp
    ((field_load b v (off := 688) (by decide)).symm.trans blocked)))

abbrev wakeOp := Form.legacyStoreImm32 (.base 2 .none) 1

theorem wake_guard (ptr : x.regs[2] = fieldAddr v 688) : wakeOp.guard x := by
  change Inside Workspace (x.regs[2] + 0#64) 4
  rw [ptr,BitVec.add_zero,← SysTransition.state_field]
  exact SysTransition.state_inside v

theorem wake_eval (ptr : x.regs[2] = fieldAddr v 688) (pc : x.pc = 0x2085ea) (s : Sample) :
    wakeOp.eval x s = (⟨0x2085f0,x.regs,x.flags,.store (fieldAddr v 688) 1#32⟩ : Direct.Effect) := by
  change (⟨x.pc + 6#64,x.regs,x.flags,.store (x.regs[2]+0#64) 1#32⟩ : Direct.Effect) = _
  rw [pc,ptr,BitVec.add_zero]
  rfl

end Kernel.Proofs.Direct.SlotModel.Schedule
