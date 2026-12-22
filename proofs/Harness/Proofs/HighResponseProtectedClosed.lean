import Harness.Proofs.HighResponseClosed
import Harness.Proofs.HighResponseProtected

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Decode Decode.Checked

theorem certProtectedResponse : ProtectedResponse :=
  protectedResponse (responseRun (highValidate highEpilogue) (responseDocument highEpilogue)
    (projectionBranch highEpilogue highUnpack (highRememberOfStrcmp certStrcmpRet)
      certStrcmpRet responseItem) (emitBranch highEpilogue))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
