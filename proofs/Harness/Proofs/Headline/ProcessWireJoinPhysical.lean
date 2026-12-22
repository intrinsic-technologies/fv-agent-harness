import Harness.Proofs.Headline.ProcessWireJoinSites
import Harness.Proofs.HelperSitesReturn
import Harness.Proofs.PrimitivePC
import Harness.Proofs.ProcessAppSendForms
import Harness.Proofs.ProcessScrubErase
import Harness.Proofs.ProcessSlotCall
import Harness.Proofs.ProcessSlotCond
import Harness.Proofs.ProcessSlotExtend
import Harness.Proofs.ProcessSlotJump
import Harness.Proofs.ProcessSlotLoadFormsProof
import Harness.Proofs.ProcessSlotMisc
import Harness.Proofs.ProcessSlotMulFormLoad
import Harness.Proofs.ProcessSlotMulFormRegStep
import Harness.Proofs.ProcessSlotReadAlu
import Harness.Proofs.ProcessSlotRegAluAdcTransport
import Harness.Proofs.ProcessSlotRegAluSbbTransport
import Harness.Proofs.ProcessSlotRegAluTransport
import Harness.Proofs.ProcessSlotRegLogic
import Harness.Proofs.ProcessSlotRegMove
import Harness.Proofs.ProcessSlotRet
import Harness.Proofs.ProcessSlotStack
import Harness.Proofs.ProcessSlotStoreAll
import Harness.Proofs.ProcessSlotStoreMov
import Harness.Proofs.ProcessSlotWord
import Harness.Proofs.ProcessSlotWriteAluProof
import Harness.Proofs.ProcessTransportAppEntryForms
import Harness.Proofs.ProcessTransportAppFinishForms
import Harness.Proofs.ProcessTransportAppHandshakeSites
import Harness.Proofs.ProcessTransportAppReadForms
import Harness.Proofs.ProcessTransportBioAssembly
import Harness.Proofs.ProcessTransportBufferForms
import Harness.Proofs.ProcessTransportCloseSitesDirect
import Harness.Proofs.ProcessTransportColdSite
import Harness.Proofs.ProcessTransportConnectSitesProofs
import Harness.Proofs.ProcessTransportEntropyCoverage
import Harness.Proofs.ProcessTransportFormAckJoined
import Harness.Proofs.ProcessTransportFormRecvJoin
import Harness.Proofs.ProcessTransportPollSitesComplete
import Harness.Proofs.ProcessTransportSendRoutine
import Harness.Proofs.ProcessTransportSendSitesCall
import Harness.Proofs.ProcessTransportSendSitesJoin
import Harness.Proofs.PushSites
import Harness.Proofs.ServiceObservableCalendarForms
import Harness.Proofs.ServiceWallTimeCoverage
import Harness.Proofs.Transport.ReceiveRoutineReturn

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem serviceFormsOfImplementations (upper : HighSites) : ServiceForms := by
  have app : AppSend.Rules :=
    ⟨stackTransport, retTransport, RegMove.replay, regAluTransport, regLogicTransport,
      ReadAlu.transport, condTransport, jumpTransport, callTransport⟩
  intro r k t p view
  exact serviceFormsOfSites
    (primitiveSitesOfForms
      ⟨RegMove.replay, regLogicTransport, regAluTransport, jumpTransport, callTransport,
        stackTransport, retTransport, loadTransport, movLoadTransport, storeTransport,
        extendTransport, ReadAlu.transport⟩
      (coldSiteOfCld cldStep))
    (BufferPC.ofForms
      ⟨regAluSteps, RegMove.transport, regLogicSteps, condStep, mulR64Step, loadForms, storeSteps,
        movStoreStep, ReadAlu.add_r64_m64, ReadAlu.cmp_m8_imm8, stackStep,
        jccRel8Step, jmpRel32Step, callRelStep, retStep⟩)
    (ConnectSites.Forms.coverage
      ⟨stackStep, callRelStep, retStep, RegMove.transport, loadForms, storeSteps, regAluSteps,
        mulRegStep, regLogicSteps, writeAluStep, extendSteps, jmpRel8Step, jccRel8Step,
        jccRel32Step, condStep⟩)
    (sendSitesOfForms
      ⟨regAluSteps, RegMove.transport, regLogicSteps, stackStep, jccRel8Step, jmpRel32Step,
        callRelStep, condStep, retStep, loadForms, storeSteps, movStoreStep, extendSteps,
        writeAluStep, ReadAlu.and_r32_m32, ReadAlu.sub_r64_m64⟩)
    (sendCallSitesOfHelpers (syscall2HelpersOf stackStep retStep))
    (pollForms stackStep callRelStep retStep RegMove.transport regAluSteps regLogicSteps
      jumpTransport condStep extendTransport loadForms storeSteps ReadAlu.transport writeAluStep)
    (pollAvailableForms stackStep callRelStep retStep RegMove.transport regLogicSteps condStep
      ReadAlu.transport)
    netCloseSites
    (xportSendOfSteps loadForms writeAluStep regAluSteps regLogicSteps RegMove.transport
      condStep jccRel32Step jccRel8Step jmpRel8Step callRelStep retStep stackStep)
    (pushSiteOfForms stackStep regAluSteps regLogicSteps RegMove.transport condStep jccRel8Step
      jccRel32Step jmpRel8Step loadForms extendSteps ReadAlu.add_r64_m64 ReadAlu.sub_r32_m32
      movStoreStep storeSteps callRelStep retStep)
    (xportRecvSiteOf
      ⟨regAluSteps, regLogicSteps, stackStep, callRelStep, jumpTransport, condStep,
        mulRegStep, retStep, loadTransport, storeTransport, movLoadTransport, movStoreTransport,
        RegMove.transport⟩)
    (ackFormsOfRules loadForms RegMove.transport regAluSteps jccRel8Step stackStep callRelStep
      writeAluStep storeSteps ReadAlu.cmp_m32_r32 ReadAlu.add_r64_m64 retStep regLogicSteps
      jmpRel8Step imulLoadImmStep)
    (wallTimeSitesOfForms
      ⟨RegMove.replay, regAluTransport, regSbbTransport, regLogicTransport, condTransport,
        stackTransport, retTransport, callTransport, jumpTransport, movLoadTransport,
        movStoreTransport, ReadAlu.transport⟩)
    (calendarSites regAluTransport regLogicTransport RegMove.subsetReplay jumpTransport condStep
      mulRegStep movLoadTransport extendTransport storeTransport stackTransport
      retTransport regAdcTransport regSbbTransport)
    (entropySitesOfSteps RegMove.transport regAluSteps regLogicSteps stackStep retStep callRelStep
      jccRel8Step jmpRel8Step condStep ReadAlu.add_r64_m64 storeSteps)
    (AppEntry.sites
      ⟨stackStep, RegMove.transport, callRelStep, regLogicSteps, ReadAlu.cmp_m8_imm8,
        jccRel8Step, regAluSteps, ReadAlu.cmp_r64_m64, movStoreStep, retStep, jccRel32Step,
        jmpRel32Step, storeSteps⟩)
    (initCallsSiteOf callRelStep)
    (handshakeSitesOfForms regLogicSteps RegMove.transport regAluSteps callRelStep jccRel8Step
      jccRel32Step jmpRel8Step storeSteps ReadAlu.cmp_r64_m64 ReadAlu.cmp_m32_imm32
      stackStep retStep)
    (sendBlockSitesOfForms stackStep callRelStep retStep regAluSteps regLogicSteps condStep
      ReadAlu.cmp_r64_m64 jccRel8Step)
    (receiveBlockSiteOfForms stackStep RegMove.transport regAluSteps regLogicSteps condStep
      jccRel8Step callRelStep mulR64Step retStep)
    (AppSend.forms app)
    (AppRead.forms app regSbbTransport)
    (AppFinishSteps.sites
      ⟨RegMove.transport, regAluSteps, regLogicSteps, stackStep, callRelStep, retStep, jccRel8Step,
        jccRel32Step, ReadAlu.cmp_m8_imm8, ReadAlu.cmp_r64_m64, storeSteps⟩)
    finishCloseSites
    (Erase.sites stackTransport RegMove.replay regLogicTransport jumpTransport storeTransport
      regAluTransport retTransport)
    upper
    (initStreamSiteOf regLogicSteps stackStep jumpTransport)
    (initConfigSiteOf regLogicSteps stackStep jumpTransport)
    (initRootsSiteOf regLogicSteps stackStep jumpTransport)
    p view

end JobChannel.HTTPS.Agent.ServiceElf.Transport
