import Harness.Proofs.HighStrcmp
import Harness.Proofs.ProcessService.HighUnpackTraversal

set_option autoImplicit false

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode

theorem highUnpack : HighUnpack :=
  highUnpackOfStrcmp Transport.certStrcmpRet

end JobChannel.HTTPS.Agent.ServiceElf.Decode
