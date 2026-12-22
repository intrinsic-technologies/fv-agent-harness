import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.AssemblySliceLayoutCursors
import Kernel.Proofs.ScheduleRunRetryPlan
import Kernel.Proofs.RunGuardRecurringSelf
import Kernel.Proofs.NicAdminMacSchedule
import Kernel.Proofs.HighCopyIngressAfterReload
import Kernel.Proofs.FlowCertAssemblyRestCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedRest)
open Schedule (Logged StartDetail)
open SlotModel (KernelChecked)
open SlotModel.Schedule (ScanFrame roundSlot roundCost scanFirst stateWord RetryStart try_logged
  switchRetry slot_different held_words ParkedBytes HeldBytes)
open SlotModel.SysTransition (RetryWords RestoreRoot slotNum slotWord)
open ProcessRun (fieldAddr)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {R : PlatformState → Prop} {i v : Fin 16} {r : Addr} {k d t : Nat} {o : StepObs}

theorem parkAnswerChecks (edge : Edge e sig k x z o) (hit : Logged e sig (StartDetail w e sig) k x z o) :
    CheckedRest w e sig b k x z o ∧ RunIngress.PairedAll w e sig b k x z o := by
  refine ⟨⟨⟨hit.startTick b,KeyHandoff.GuardCheck.startup ⟨hit.1.1,hit.2⟩ edge⟩,
    .inl (NicAdmin.Mac.starting hit.1.1.toStartCheck hit.1.2)⟩,?_⟩
  exact RunIngress.PairedAll.any (.inr (.inr (.inl hit.1.1)))

end Kernel.Proofs.Direct.RunGuardCold
