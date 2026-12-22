import Harness.Proofs.HighItemSpec
import Harness.Proofs.HighStrcmpSpec
import Harness.Proofs.ProcessService.HighRememberSpec
import Harness.Proofs.ProcessService.HighUnpackSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

def ProjectionBranch : Prop :=
  HighEpilogue → HighUnpack → HighRemember → Transport.HighStrcmp → HighItem → HighProject

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
