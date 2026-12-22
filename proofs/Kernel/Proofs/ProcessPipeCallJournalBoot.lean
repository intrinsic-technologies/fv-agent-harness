import Kernel.Proofs.ProcessPipeCallHistory
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Images
import Kernel.Proofs.ProcessPipeCallGuards
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.AssemblyMatchedTransport
import Kernel.Proofs.GuaranteesFromCoverage
import Kernel.Proofs.UserCopyCoverage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat}
local notation "run" => traceWith e sig b

theorem physicalRows {t : Nat} (boot : Booted pin w e b) (first : FirstUser run k)
    (lo : k ≤ t) (cov : CoveredPrefix e sig b (t+1)) :
    SlotModel.SysTransition.RowsAt e sig b t :=
  rowsOfStep boot (ProcessBoundary.replay boot) first lo cov ProcessBoundary.family.work.physical.step

theorem physicalReceipts (boot : Booted pin w e b) (first : FirstUser run k)
    (cov : CoveredPrefix e sig b (k+n)) :
    ProcessView.Rings.Journal run k n ∧ ScalarAttempts w e sig b k n := by
  have conf : Definitions.ConfinementGuarantee pin Kernel.Proofs.selectedDestination :=
    (Kernel.Proofs.Guarantees.guaranteesOfCoverage Direct.CopyGuard.coverage).2.1
  exact attemptsOfRows conf boot (ProcessBoundary.replay boot) first cov
    (fun m lt => physicalRows boot first (Nat.le_add_right k m) (cov.mono (by omega)))

theorem receipts : Receipts := fun boot first cov => physicalReceipts boot first cov

end Kernel.Proofs.Direct.ProcessPipeCall
