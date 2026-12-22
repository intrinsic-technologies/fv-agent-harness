import Harness.Proofs.ProcessTransportHighJoin
import Harness.Proofs.HighPC18e5
import Harness.Proofs.HighPC1bda
import Harness.Proofs.HighPC1e70
import Harness.Proofs.HighPC2100Tail
import Harness.Proofs.HighPC239dCoverage
import Harness.Proofs.HighPC2670Sites
import Harness.Proofs.HighPC2920Forms
import Harness.Proofs.HighPC2bcaSites
import Harness.Proofs.HighPC2e00
import Harness.Proofs.HighPC3040Range
import Harness.Proofs.HighPC3350Ranges
import Harness.Proofs.HighPC3660Proof
import Harness.Proofs.HighPC3970Coverage
import Harness.Proofs.HighPC3c80Range
import Harness.Proofs.HighPC3fbeSites
import Harness.Proofs.HighPC4230
import Harness.Proofs.HighPC4490
import Harness.Proofs.HighPC4710
import Harness.Proofs.HighPC4991Proof
import Harness.Proofs.ProcessSlotCall
import Harness.Proofs.ProcessSlotCallRel
import Harness.Proofs.ProcessSlotCond
import Harness.Proofs.ProcessSlotCondLoad
import Harness.Proofs.ProcessSlotExtend
import Harness.Proofs.ProcessSlotJump
import Harness.Proofs.ProcessSlotLoadFormsProof
import Harness.Proofs.ProcessSlotReadAlu
import Harness.Proofs.ProcessSlotRegAluSbbTransport
import Harness.Proofs.ProcessSlotRegAluTransport
import Harness.Proofs.ProcessSlotRegLogic
import Harness.Proofs.ProcessSlotRegMove
import Harness.Proofs.ProcessSlotRet
import Harness.Proofs.ProcessSlotStack
import Harness.Proofs.ProcessSlotStoreAll
import Harness.Proofs.ProcessSlotWord
import Harness.Proofs.ProcessSlotWriteAlu32Proof
import Harness.Proofs.ProcessSlotWriteAluProof

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem highSites : HighSites :=
  highSitesOfRanges
    (HighPC18e5.sitesOfTransport
      RegMove.replay regLogicTransport regAluTransport jumpTransport condTransport
      loadTransport storeTransport ReadAlu.transport stackTransport
      callTransport retTransport)
    (HighPC1bda.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, jumpTransport, condTransport,
       stackTransport, callRelStep, extendTransport, storeTransport, loadTransport,
       ReadAlu.transport⟩)
    (HighPC1e70.sitesOfRules
      ⟨RegMove.replay, regLogicTransport, regAluTransport, condTransport, loadTransport,
       extendTransport, storeTransport, ReadAlu.transport, jumpTransport, callTransport⟩)
    (HighPC2100.sitesOfFamilies
      ⟨RegMove.replay, regAluTransport, regLogicTransport, condTransport, condLoadTransport,
       jumpTransport, callTransport, stackTransport, retTransport, loadTransport,
       storeTransport, extendTransport, ReadAlu.transport⟩)
    (HighPC239d.sitesOfTransport
      ⟨RegMove.replay, regAluTransport, regLogicTransport, condTransport, jumpTransport,
       stackTransport, callTransport, movLoadTransport, movStoreTransport, loadTransport,
       storeTransport, extendTransport, ReadAlu.transport⟩)
    (HighPC2670.sitesOfTransport
      RegMove.replay regAluTransport regLogicTransport jumpTransport callTransport
      stackTransport retTransport movLoadTransport movStoreTransport loadTransport
      storeTransport extendTransport writeAlu32Transport)
    (HighPC2920.sitesOfFamilies
      ⟨RegMove.replay, regAluTransport, regSbbTransport, regLogicTransport, condTransport,
       jumpTransport, stackTransport, callTransport, retTransport, loadTransport,
       storeTransport, movLoadTransport, movStoreTransport, extendTransport, ReadAlu.transport,
       writeAlu32Transport, writeAluTransport⟩)
    (HighPC2bca.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, jumpTransport, stackTransport,
       callTransport, loadTransport, storeTransport, movLoadTransport, movStoreTransport,
       extendTransport, ReadAlu.transport, writeAlu32Transport⟩)
    (HighPC2e00.sitesOfRules
      ⟨regAluTransport, regLogicTransport, RegMove.replay, jumpTransport, condTransport,
       stackTransport, callTransport, retTransport, loadTransport, storeTransport,
       movLoadTransport, extendTransport, ReadAlu.transport, writeAlu32Transport⟩)
    (HighPC3040.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, regSbbTransport, jumpTransport,
       stackTransport, callTransport, condTransport, ReadAlu.transport, loadTransport,
       storeTransport, movLoadTransport, movStoreTransport, extendTransport⟩)
    (HighPC3350.ofRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, jumpTransport, condTransport,
       callTransport, movLoadTransport, movStoreTransport, loadTransport, extendTransport,
       storeTransport, ReadAlu.transport⟩)
    (HighPC3660.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, condTransport, jumpTransport,
       callTransport, loadTransport, storeTransport, extendTransport, movLoadTransport,
       movStoreTransport, ReadAlu.transport⟩)
    (HighPC3970.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, jumpTransport, callTransport,
       loadTransport, storeTransport, movLoadTransport, movStoreTransport, ReadAlu.transport⟩)
    (HighPC3c80.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regSbbTransport, regLogicTransport, condTransport,
       loadTransport, storeTransport, movLoadTransport, movStoreTransport, ReadAlu.transport,
       jumpTransport, callTransport, stackTransport, retTransport⟩)
    (HighPC3fbe.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, jumpTransport, callTransport,
       stackTransport, retTransport, loadTransport, storeTransport, extendTransport,
       movLoadTransport, movStoreTransport, ReadAlu.transport⟩)
    (HighPC4230.sitesOfRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, condTransport, jumpTransport,
       callTransport, stackTransport, retTransport, loadTransport, storeTransport,
       movLoadTransport, movStoreTransport, extendTransport, ReadAlu.transport⟩)
    (HighPC4490.sitesOfRules
      RegMove.replay regAluTransport regLogicTransport condTransport jumpTransport
      stackTransport callTransport retTransport movLoadTransport loadTransport storeTransport
      ReadAlu.transport)
    (HighPC4710.sitesOfForms
      ⟨RegMove.replay, regAluTransport, regLogicTransport, condTransport, jumpTransport,
       callTransport, stackTransport, retTransport, movLoadTransport, movStoreTransport,
       loadTransport, storeTransport, ReadAlu.transport⟩)
    (HighPC4991.ofRules
      ⟨RegMove.replay, regAluTransport, regLogicTransport, condTransport, jumpTransport,
       stackTransport, callTransport, retTransport, loadTransport, storeTransport,
       movLoadTransport, movStoreTransport, ReadAlu.transport⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
