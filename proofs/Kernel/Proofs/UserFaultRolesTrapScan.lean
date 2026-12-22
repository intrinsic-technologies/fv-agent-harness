import Kernel.Proofs.UserFaultRolesReject
import Kernel.Proofs.PrepCleanupFollowRich
import Kernel.Proofs.ProcessRunClose
import Kernel.Proofs.RunGuardAnswerOrphanPlan
import Kernel.Proofs.UserFaultCleanupEvent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Roles RoleStep RoleBytes)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (exitStatus)
open OrphanScan.Log (Code Allowed RoleChange)
open Registry.PC.Journal (kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev TrapScanStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o =>
    (Trap.Checked w e sig k a c o ∧ RunControl a) ∧ RoleChange a c ∧
      Frame Registry.fileBytes a.cpu.external c.cpu.external ∧
      RunMac.BeforeStore e (raiseSignal (sig k) a)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c d : PlatformState} {o r : StepObs} {x : View} {Q : View → Prop}

theorem TrapScanStep.cleanup {j : Nat} (h : TrapScanStep w e sig j a c o) :
    CleanupStep w e sig j a c o := CleanupStep.trap h.1.1.1

theorem trapScan_tick {s : TraceStates} {j : Nat} (h : TrapScanStep w e sig j (s j) c o)
    (r : Roles s j) : RoleStep (s j) c ∧ Registry.PC.skip (s j) :=
  ⟨h.1.2.1.step r,h.2⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut
