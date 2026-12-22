import Kernel.Proofs.RunGuardExitTyped
import Kernel.Proofs.RunGuardFaultReject
import Kernel.Proofs.FlowCertAssemblyRestCases
import Kernel.Proofs.HighCopyIngressAfterCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick CheckedRest)
open SlotModel.FaultDispatch (Context Resources ExitStack CleanupStep cleanupCost
  IdleControl dispatchCheckedTick boot_outside exitLive)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick RichStep)
open SlotModel.ProcessRun (releaseCost exitStatus)
open SlotModel.SysTransition (BadStart)
open SlotModel.Schedule (RoundEntry scanFirst roundCost OutsideScan Tried)
open UserMap (cr3Addr)
open RunIngress (PairedAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

def TrapReleaseStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b g : PlatformState) (i : Fin 16) : Check := fun k x y o =>
  ReleaseTick w e sig g i k x y o ∨ CleanTick w e sig b k x y o

def TrapReturnStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => TrapScanStep w e sig k x y o ∨ IdleControl w e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g z x y : PlatformState} {m t k : Nat} {i : Fin 16} {o : StepObs}

theorem cleanupEdges (hit : CleanupStep w e sig k x y o)
    (checked : CheckedTick w e sig b k x y o) (stores : RunMac.BeforeStore e (raiseSignal (sig k) x)) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  ⟨⟨checked,.quiet stores hit.live.quiet.2.2⟩,.ofCleanup hit⟩

theorem avoidTrapEdges {P : Addr → Prop}
    (hit : SlotModel.FaultDispatch.AvoidTrap.Step P w e sig k x y o) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  cleanupEdges (.trap hit.1.1.1) (dispatchCheckedTick hit.1.1.1 hit.1.1.2) hit.1.2.2

theorem cleanEdges (hit : CleanTick w e sig b k x y o) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  cleanupEdges hit.1.1 hit.1.2 hit.2.2.1

theorem idleEdges (hit : IdleControl w e sig k x y o) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  cleanupEdges (.trap hit.1.1.1) (IdleControl.checked hit) hit.1.1.2.1

theorem TrapReleaseStep.edges (hit : TrapReleaseStep w e sig b g i k x y o) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  hit.elim (fun step => avoidTrapEdges step) cleanEdges

theorem TrapReturnStep.edges (hit : TrapReturnStep w e sig k x y o) :
    CheckedRest w e sig b k x y o ∧ PairedAll w e sig b k x y o :=
  hit.elim (fun step => cleanupEdges (TrapScanStep.cleanup step)
    (dispatchCheckedTick step.1.1.1 step.1.1.2) step.1.2.2.2) (fun step => idleEdges step)

end Kernel.Proofs.Direct.RunGuardCold
