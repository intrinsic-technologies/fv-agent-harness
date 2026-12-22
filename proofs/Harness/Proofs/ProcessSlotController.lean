import Harness.Proofs.ProcessCoreSitesProof
import Harness.Proofs.ProcessSlotRet
import Harness.Proofs.ProcessSlotRegLogic
import Harness.Proofs.ProcessSlotLoadFormsProof
import Harness.Proofs.ProcessSlotRegAluTransport
import Harness.Proofs.ProcessSlotRegAluSbbTransport
import Harness.Proofs.ProcessSlotReadAlu
import Harness.Proofs.ProcessSlotCond
import Harness.Proofs.ProcessSlotCallRel
import Harness.Proofs.ProcessSlotRegMove
import Harness.Proofs.ProcessCoreSitesCoverage
import Harness.Proofs.ProcessCoreSitesJump
import Harness.Proofs.ProcessCoreSitesStack
import Harness.Proofs.ProcessCoreSitesMemory
import Harness.Proofs.ProcessCoreSitesMove
import Harness.Proofs.ProcessCoreSitesAlu
import Harness.Proofs.ProcessCoreSitesLogic
import Harness.Proofs.ProcessCoreSitesMisc
import Harness.Proofs.ProcessCoreWidth
import Harness.Proofs.ProcessSlotWord
import Harness.Proofs.ProcessSlotStoreAll
import Harness.Proofs.ProcessSlotExtend
import Harness.Proofs.ProcessSlotStack
import Harness.Proofs.ProcessSlotJump
import Harness.Proofs.ProcessSlotMisc

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites
open JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport

theorem physicalControllerSites : ControllerSites :=
  JobChannel.HTTPS.Agent.ProcessCore.Sites.proof jumpTransport stackTransport callRelStep
    retTransport loadTransport storeTransport extendTransport ReadAlu.transport
    RegMove.replay regAluTransport regSbbTransport regLogicTransport condTransport miscTransport

end JobChannel.HTTPS.Agent.ProcessCore.Sites
