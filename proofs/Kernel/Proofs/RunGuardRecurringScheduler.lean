import Kernel.Proofs.RunGuardRecurringOrphan
import Kernel.Proofs.UserFaultAfterScanDevice
import Kernel.Proofs.ScheduleRunRoundEntry
import Kernel.Proofs.UserFaultOrphanScan
import Kernel.Proofs.UserFaultCheckedResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel (ReleaseVisit)
open SlotModel.ProcessRun (exitStatus releaseCost)
open SlotModel.FaultDispatch (Resources AtOrphan AfterScan cleanupCost CleanupStep)
open SlotModel.Schedule (scanFirst)
open UserFault (Hardware)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

structure FaultPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (i : Fin 16)
    (cost t : Nat) (z : PlatformState) : Prop where
  history : ∃ (v : Int) (hv : Hardware v), ∃ l d j c r a n u scan,
    TrapExit w e sig b k x y i v hv l d ∧
    ReleaseVisit w e sig i i 0x123ff00 0x200d7d l d j c ∧
    j + cleanupCost d.cpu.external i i ≤ r ∧ AtOrphan w e sig k x y i v hv l d r a ∧
    0 < scan ∧ r+scan ≤ n ∧ n+11 ≤ t ∧
    AfterScan w e sig i (exitStatus (view d)) r a n u t z ∧
    cost = SlotModel.FaultDispatch.cost v hv + releaseCost (view d) i 0x123ff00 +
      cleanupCost d.cpu.external i i + (scan+11)
  checked : Span e sig (CheckedTick w e sig b) (k+1) y t z
  length : k+1+cost ≤ t
  first : scanFirst z.cpu.external = 0
  live : ∀ s, Transport.live ProcessRun.lm z s ↔ s ≠ i ∧ Transport.live ProcessRun.lm x s
  registered : RunService.Registration e sig b t z
  covered : CoveredPrefix e sig b t
  actual : traceWith e sig b t = z
  edges : Span e sig (RunEdge w e sig) 0 b t z

end Kernel.Proofs.Direct.RunGuardCold
