import Harness.Proofs.ProcessToolsCertifiedMoves
import Harness.Proofs.ProcessToolsCertifiedJumps
import Harness.Proofs.ProcessToolsCertifiedStack
import Harness.Proofs.ProcessToolsCertifiedWords

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open ToolsTrace Harness.Proofs.ProcessSlotTransport

def tableOffsets : List Nat :=
  registerOffsets ++ (jumpOffsets ++ (fixedStackOffsets ++ wordOffsets))

theorem tableOffsets_cert {i : Nat} (h : i ∈ tableOffsets) : CertAt i := by
  unfold tableOffsets at h
  rcases List.mem_append.mp h with h | h
  · exact registerOffsets_cert h
  rcases List.mem_append.mp h with h | h
  · exact jumpOffsets_cert h
  rcases List.mem_append.mp h with h | h
  · exact fixedStackOffsets_cert h
  · exact wordOffsets_cert h

theorem siteForms_of_tableRest
    (rest : ∀ i, ordinaryAt i = true → i ∉ tableOffsets → CertAt i) :
    SiteForms certifiedForm :=
  siteForms_of_covered tableOffsets (fun _ h => tableOffsets_cert h) rest

end JobChannel.HTTPS.Agent.ProcessTools.Certified
