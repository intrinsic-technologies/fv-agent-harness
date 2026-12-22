import Kernel.Proofs.LoaderBoundarySlotJournal
import Kernel.Proofs.ScheduleRunBasePlan
import Kernel.Proofs.ScheduleRunFxReplay

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {j : Option (Fin 16)}

theorem noStores (log : MacLog.Replays e a) (empty : storesAt e a = []) :
    RunMac.BeforeStore e a :=
  .high log (by simp [empty])

variable [Kernel.Proofs.NetworkConfig]

theorem pause (irq : SlotModel.KernelInterruption w e sig k b c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) b) := by
  apply RunMac.BeforeStore.high irq.replays
  intro p z mem
  cases irq with
  | enter h =>
    have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) h.trip.delivery.stores p z mem
    rw [InterruptFrame.inside] at hit
    omega
  | leave h =>
    rw [h.trip.restore.stores] at mem
    contradiction

theorem ordinary (step : SlotModel.KernelChecked w e sig k b c o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) b))) :
    RunMac.BeforeStore e (raiseSignal (sig k) b) ∧ o.mmioWrites = [] := by
  refine ⟨?_,step.live.quiet.2.2⟩
  rcases step with irq | ⟨_,r⟩
  · exact pause irq
  obtain ⟨_,issue,_⟩ := r.bus
  rw [issue.log] at safe
  exact SlotModel.LoaderBoundary.beforeStore issue safe

theorem control (ctl : Schedule.Control w e sig k b c o)
    (log : MacLog.Replays e (raiseSignal (sig k) b)) :
    RunMac.BeforeStore e (raiseSignal (sig k) b) ∧ o.mmioWrites = [] :=
  ⟨noStores log ctl.stores,ctl.live.quiet.2.2⟩

theorem save (step : FxState.SaveLive w e sig k b c o i)
    (log : MacLog.Replays e (raiseSignal (sig k) b)) :
    RunMac.BeforeStore e (raiseSignal (sig k) b) ∧ o.mmioWrites = [] := by
  refine ⟨⟨log,?_,Schedule.save_skip step⟩,step.tracked.quiet.2.2⟩
  rw [step.stores]
  intro u v mem
  have region := FxState.saveJournal_dest _ _ mem
  exact Workspace.code (MacLog.cfg_imm u) (FxState.Save.region_workspace i region)

theorem restore (step : FxState.RestoreLive w e sig k b c o i)
    (log : MacLog.Replays e (raiseSignal (sig k) b)) :
    RunMac.BeforeStore e (raiseSignal (sig k) b) ∧ o.mmioWrites = [] :=
  ⟨noStores log step.stores,step.tracked.quiet.2.2⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
