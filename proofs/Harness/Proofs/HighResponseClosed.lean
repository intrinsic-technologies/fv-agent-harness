import Harness.Proofs.HighResponse
import Harness.Proofs.HighAtom
import Harness.Proofs.HighAtomCall
import Harness.Proofs.HighNumber
import Harness.Proofs.HighClose
import Harness.Proofs.HighDoc
import Harness.Proofs.HighDocMember
import Harness.Proofs.HighEmit
import Harness.Proofs.HighItem
import Harness.Proofs.HighProject
import Harness.Proofs.HighStrcmp
import Harness.Proofs.HighStrcmpInvoke
import Harness.Proofs.ProcessService.HighQuote
import Harness.Proofs.ProcessService.HighRemember
import Harness.Proofs.ProcessService.HighUnpack
import Harness.Proofs.ProcessService.HighPartsClosed
import Harness.Proofs.ProcessService.HighLabel
import Harness.Proofs.ProcessService.HighLabelAdd

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Decode Decode.Checked

theorem responseDocument : DocumentBranch := by
  have quoted : HighQuoteCall := @quoteCall highQuote
  have members : HighEpilogue → HighMember := fun exit =>
    highMember exit quoted highStrcmpInvoke certStrcmpRet
  have atom : HighEpilogue → HighAtom := fun exit =>
    highAtom exit quoted (highNumber exit AtomWalk.storeKind AtomWalk.gate)
  exact documentBranch members atom highClose

theorem responseItem : HighItem :=
  highItem highEpilogue highUnpack (highRememberOfStrcmp certStrcmpRet)
    certStrcmpRet Decode.Parts.highPartsClosed highLabel highAdd

theorem certResponse : HighResponse :=
  Decode.Checked.response responseDocument projectionBranch emitBranch
    highUnpack (highRememberOfStrcmp certStrcmpRet) certStrcmpRet responseItem

end JobChannel.HTTPS.Agent.ServiceElf.Transport
