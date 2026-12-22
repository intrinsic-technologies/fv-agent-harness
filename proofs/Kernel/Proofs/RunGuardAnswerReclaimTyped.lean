import Kernel.Proofs.RunGuardFaultRejectTyped
import Kernel.Proofs.RunGuardAnswerRelease

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick CheckedRest UserResources)
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (RoundEntry scanFirst prior_of_scan)
open SlotModel.SysTransition (CanResume badExitCost Reschedule reloadRecorded)
open SlotModel.FaultDispatch (cleanupCost CleanupStep)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (releaseCost exitStatus OrphanEntry)
open RunIngress (PairedAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

inductive ReclaimTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  | journal : Registry.PC.Journal.Step w e sig k x y o → ReclaimTick w e sig b i k x y o
  | release {g : PlatformState} : ReleaseTick w e sig g i k x y o → ReclaimTick w e sig b i k x y o
  | unmap : CleanTick w e sig b k x y o → ReclaimTick w e sig b i k x y o
  | orphan : Log.Step w e sig k x y o → ReclaimTick w e sig b i k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c u : PlatformState} {k l j t cost : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem rejectKernelEdges (hit : KernelChecked w e sig k x y o)
    (ctl : RunControl x) (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  ⟨⟨SlotModel.ControlledKernel.checked ⟨hit,ctl⟩ b,.ordinary hit safe⟩,.any (.kernel hit)⟩

theorem ReclaimTick.edges (hit : ReclaimTick w e sig b i k x y o) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o := by
  cases hit with
  | journal step => exact rejectKernelEdges step.1.kernel step.1.control step.1.safe
  | release step => exact avoidTrapEdges step
  | unmap step => exact cleanEdges step
  | orphan step => exact rejectKernelEdges step.1.kernel step.1.control step.1.safe

theorem ReclaimTick.checked (hit : ReclaimTick w e sig b i k x y o) :
    CheckedTick w e sig b k x y o := hit.edges.1.1

end Kernel.Proofs.Direct.RunGuardCold
