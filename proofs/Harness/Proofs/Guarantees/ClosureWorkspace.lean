import Harness.Proofs.Guarantees.ProcessWorkspaceAssembly
import Harness.Proofs.ProcessWorkspaceRoles
import Harness.Proofs.Guarantees.FileHistorySpec
import Harness.Proofs.ProcessFileBytesSpec
import Harness.Proofs.ProcessFilePoolSpec
import Harness.Proofs.ProcessWorkspacePrefixSpec
import Harness.Proofs.ProcessWorkspaceRanks
import Harness.Proofs.ProcessWorkRunSpec
import Kernel.Proofs.ServiceNoFileSpec

set_option autoImplicit false
namespace Harness.Proofs.Headline
open Harness.Proofs.ProcessToolFiles
open Harness.Proofs.ProcessWorkspace
open Kernel.Proofs.Direct.ServiceNoFile (AtUser)

def WorkspaceEffectsClosure : Prop :=
  FileEvidenceAtCuts → OpenHistoryAtCuts → ByteHistoryAtCuts → AtUser →
    ForPrefix OpenNotRun → ForPrefix PipeRun → ForPrefix ParentNetwork →
    ForPrefix Direct → ForPrefix PipeClosed →
    (ForPrefix fun r k n => OpenClosed r k n → PipeClosed r k n → AllocationVacancy r k n) →
    (AfterStart fun r k n =>
      AllocationVacancy r k n → OpenTwo r k n → ProcessWorkRun.Run r k n) →
    ProcessWorkspace.AtCuts

theorem closeWorkspaceEffects : WorkspaceEffectsClosure := by
  intro files opened bytes excluded ordinary pipes net direct released physical run
  exact ProcessWorkspace.assemble files opened bytes (rolesOfKernel (@excluded))
    ordinary pipes net direct released physical run

end Harness.Proofs.Headline
