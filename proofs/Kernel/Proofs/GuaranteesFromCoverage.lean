import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.AssemblyMatchedTargets
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.VisitTxSendRow
import Kernel.Proofs.PhysicalGuarantees

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Guarantees
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.NetRun.DenialVisit (MatchedFamily queueTargetsOfTwo)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (execLive)
open Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx (txLive)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem guaranteesOfCoverage (sites : Direct.CopyGuard.Coverage) :
    selectedEgressGuarantee ∧ selectedConfinementGuarantee ∧ selectedIngressGuarantee := by
  have family : MatchedFamily := ⟨execLive,txLive⟩
  exact Refinement.guaranteesOfChecked (queueTargetsOfTwo execLive txLive) family.guards
    family.dma sites

end Kernel.Proofs.Guarantees
