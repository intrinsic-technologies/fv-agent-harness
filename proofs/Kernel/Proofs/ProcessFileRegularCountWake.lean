import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ScheduleRunParkWakeTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (raxCell rax_nat)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem wake {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {v : Fin 16} {k : Nat} {x y : PlatformState} {o : StepObs} (hw : valid w)
    (hit : RunGuardCold.ParkWakeTick v w e sig k x y o)
    (old : account x.cpu.external) : account y.cpu.external := by
  refine switched hit.outside ?_ old
  have pause (irq : SlotModel.Trap.Interruption w e sig k x y o) :
      active y.cpu.external v ↔ active x.cpu.external v := by
    have fr : Frame Inputs x.cpu.external y.cpu.external :=
      irq.stable.mono fun _ hp => Inputs.stable hw hp
    unfold active
    rw [stateWord.frame fr v]
  rcases hit.step.1 with irq | ⟨_,retired⟩
  · exact pause irq
  rcases hit.source with irq | ⟨blocked,d,opAt,log⟩
  · exact pause irq
  obtain ⟨t,bus,svc⟩ := retired.bus
  obtain ⟨r,mem,history⟩ := bus.replays
  have fr : Frame Inputs r y.cpu.external := by
    rw [Option.some.inj (mem.symm.trans bus.uniform.1.ram)]
    exact svc.frame.mono fun _ hp => (Inputs.stable hw hp).2
  rw [log,(raised_fields (sig k) x).2.2.2.2.1] at history
  refine ⟨fun _ => .inr blocked,fun _ => ?_⟩
  unfold active
  rw [stateWord.frame fr v]
  rcases opAt with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · rw [Eq.trans history (Eq.symm (MacLog.Journal.store x.cpu.external (raxCell v) x.cpu.GPR[0]))]
    right
    refine Eq.trans ?_ blocked
    have := rax_nat v
    have := field_nat v (off := 688) (by decide)
    unfold stateWord
    exact read_past _ _ _ _ _ (by unfold Separate; omega)
  rw [Eq.trans history (Eq.symm (MacLog.Journal.store x.cpu.external (fieldAddr v 688) 1#32))]
  left
  exact read_back _ _ 1#32 rfl (by decide)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
