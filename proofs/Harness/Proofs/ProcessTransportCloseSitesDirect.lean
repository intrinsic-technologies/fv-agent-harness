import Harness.Proofs.ProcessTransportCloseSites
import Harness.Proofs.ProcessSlotRegMove
import Harness.Proofs.ProcessSlotRegAluTransport
import Harness.Proofs.ProcessSlotRegLogic
import Harness.Proofs.ProcessSlotJump
import Harness.Proofs.ProcessSlotStack
import Harness.Proofs.ProcessSlotCallRel
import Harness.Proofs.ProcessSlotLoadFormsProof
import Harness.Proofs.ProcessSlotReadAluCompare
import Harness.Proofs.ProcessSlotReadAluImmediate
import Harness.Proofs.ProcessSlotStoreAll
import Harness.Proofs.ProcessSlotRet

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem finishCloseSites : FinishCloseSites :=
  finishCloseSite callRelStep

theorem netCloseSites : NetCloseSites :=
  netCloseSite RegMove.transport regAluSteps regLogicSteps jccRel8Step stackStep
    callRelStep loadForms ReadAlu.cmp_r32_m32 ReadAlu.cmp_m32_imm8
    ReadAlu.cmp_m64_imm8 storeSteps retStep

end JobChannel.HTTPS.Agent.ServiceElf.Transport
