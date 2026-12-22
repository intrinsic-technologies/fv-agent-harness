import Harness.Proofs.HighResponseAssembly
import Harness.Proofs.HighResponseEpilogue
import Harness.Proofs.HighResponseValidate
import Harness.Proofs.HighDocSpec
import Harness.Proofs.HighProjectSpec
import Harness.Proofs.HighEmitSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

theorem response (document : DocumentBranch) (project : ProjectionBranch)
    (emit : EmitBranch) (unpack : HighUnpack) (remember : HighRemember)
    (compareStrings : Transport.HighStrcmp) (item : HighItem) : Transport.HighResponse :=
  highResponse (highValidate highEpilogue) (document highEpilogue)
    (project highEpilogue unpack remember compareStrings item) (emit highEpilogue)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
