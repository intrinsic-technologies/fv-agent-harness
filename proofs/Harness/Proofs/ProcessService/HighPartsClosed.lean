import Harness.Proofs.ProcessService.HighParts
import Harness.Proofs.ProcessService.HighUnpack
import Harness.Proofs.ProcessService.HighLabel
import Harness.Proofs.ProcessService.HighLabelAdd

set_option autoImplicit false

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts

theorem highPartsClosed : HighParts :=
  highParts highUnpack Transport.certStrcmpRet Decode.Checked.highLabel Decode.Checked.highAdd

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts
