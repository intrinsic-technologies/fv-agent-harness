import Harness.Proofs.ProcessTransportSendSites
import Harness.Proofs.ProcessTransportSendSitesRange
import Harness.Proofs.ProcessTransportSendSitesAlu
import Harness.Proofs.ProcessTransportSendSitesLoad
import Harness.Proofs.ProcessTransportSendSitesLogic
import Harness.Proofs.ProcessTransportSendSitesMove
import Harness.Proofs.ProcessTransportSendSitesStack
import Harness.Proofs.ProcessTransportSendSitesStore
import Harness.Proofs.ProcessTransportSendSitesMemory
import Harness.Proofs.ProcessTransportSendSitesFlow
import Harness.Proofs.ProcessTransportSendSitesRet

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

namespace Sender
structure Steps : Prop where
  alu : RegAluSteps
  regMove : RegMove.Transport
  logic : RegLogicSteps
  stack : StackStep
  branch : JccRel8Step
  jump : JmpRel32Step
  call : CallRelStep
  cond : CondStep
  ret : RetStep
  load : LoadForms
  store : StoreSteps
  store64 : MovStoreStep
  extend : ExtendSteps
  writeAlu : WriteAluStep
  readAnd : ReadAlu.AndR32M32
  readSub : ReadAlu.SubR64M64

variable {r : KernelRun} {k t : Nat}

private theorem blockEntry (rules : Steps) (p : Horizon r k t) : SenderEntrySites r t where
  at3f4 := at3f4 p rules.stack
  at3f5 := at3f5 p rules.regMove
  at3f8 := at3f8 p rules.stack
  at3fa := at3fa p rules.stack
  at3fc := at3fc p rules.stack
  at3fe := at3fe p rules.stack
  at400 := at400 p rules.stack
  at401 := at401 p rules.alu
  at405 := at405 p rules.regMove
  at407 := at407 p rules.logic
  at40a := at40a p rules.regMove
  at40e := at40e p rules.alu
  at412 := at412 p rules.alu
  at419 := at419 p rules.branch
  at41b := at41b p rules.regMove
  at422 := at422 p rules.store64
  at429 := at429 p rules.store
  at433 := at433 p rules.regMove
  at438 := at438 p rules.jump
  at43d := at43d p rules.regMove
  at440 := at440 p rules.store
  at443 := at443 p rules.store64
  at447 := at447 p rules.regMove
  at44b := at44b p rules.store64
  at44f := at44f p rules.regMove
  at454 := at454 p rules.store64
  at458 := at458 p rules.store64
  at45c := at45c p rules.regMove
  at461 := at461 p rules.regMove
  at468 := at468 p rules.regMove
  at46f := at46f p rules.regMove
  at474 := at474 p rules.regMove
  at477 := at477 p rules.call
  at47c := at47c p rules.regMove
  at483 := at483 p rules.regMove

private theorem blockHeader (rules : Steps) (p : Horizon r k t) : SenderHeaderSites r t where
  at48a := at48a p rules.regMove
  at48f := at48f p rules.call
  at494 := at494 p rules.store
  at49e := at49e p rules.regMove
  at4a3 := at4a3 p rules.store
  at4a9 := at4a9 p rules.store
  at4af := at4af p
  at4b6 := at4b6 p rules.store
  at4bc := at4bc p rules.store
  at4c2 := at4c2 p rules.store
  at4cc := at4cc p rules.store
  at4d5 := at4d5 p rules.load
  at4dc := at4dc p rules.regMove
  at4df := at4df p rules.logic
  at4e2 := at4e2 p rules.regMove
  at4e5 := at4e5 p rules.logic
  at4e7 := at4e7 p rules.store
  at4ed := at4ed p rules.load
  at4f4 := at4f4 p rules.regMove
  at4f7 := at4f7 p rules.logic
  at4fa := at4fa p rules.regMove
  at4fd := at4fd p rules.logic
  at4ff := at4ff p rules.store
  at505 := at505 p rules.logic
  at507 := at507 p rules.regMove
  at50e := at50e p rules.extend
  at514 := at514 p rules.logic
  at518 := at518 p rules.regMove
  at51b := at51b p rules.alu
  at51d := at51d p rules.alu
  at521 := at521 p rules.alu
  at525 := at525 p rules.branch
  at527 := at527 p rules.alu
  at52d := at52d p rules.branch
  at52f := at52f p rules.regMove

private theorem blockIp (rules : Steps) (p : Horizon r k t) : SenderIpSites r t where
  at534 := at534 p rules.regMove
  at537 := at537 p rules.logic
  at53b := at53b p rules.logic
  at53d := at53d p rules.alu
  at540 := at540 p rules.alu
  at542 := at542 p rules.branch
  at544 := at544 p rules.logic
  at546 := at546 p rules.logic
  at54a := at54a p rules.extend
  at551 := at551 p rules.logic
  at555 := at555 p rules.store
  at55c := at55c p rules.store
  at563 := at563 p rules.extend
  at56a := at56a p rules.store
  at570 := at570 p rules.store
  at576 := at576 p rules.load
  at579 := at579 p rules.regMove
  at57b := at57b p rules.logic
  at57e := at57e p rules.store
  at584 := at584 p rules.regMove
  at586 := at586 p rules.logic
  at589 := at589 p rules.store
  at58f := at58f p rules.store
  at595 := at595 p rules.store
  at59b := at59b p rules.regMove
  at59e := at59e p rules.logic
  at5a1 := at5a1 p rules.logic
  at5a4 := at5a4 p rules.readAnd
  at5aa := at5aa p rules.regMove
  at5ac := at5ac p rules.logic
  at5af := at5af p rules.store
  at5b6 := at5b6 p rules.regMove
  at5b8 := at5b8 p rules.logic
  at5bb := at5bb p rules.store
  at5c2 := at5c2 p rules.store

private theorem blockTcp (rules : Steps) (p : Horizon r k t) : SenderTcpSites r t where
  at5c8 := at5c8 p rules.store
  at5ce := at5ce p
  at5d2 := at5d2 p rules.logic
  at5d5 := at5d5 p rules.store
  at5db := at5db p rules.store
  at5e2 := at5e2 p rules.regMove
  at5e7 := at5e7 p rules.readSub
  at5ee := at5ee p rules.regMove
  at5f3 := at5f3 p rules.alu
  at5f6 := at5f6 p rules.cond
  at5fa := at5fa p rules.store
  at600 := at600 p rules.store
  at606 := at606 p rules.store
  at610 := at610 p rules.logic
  at612 := at612 p rules.branch
  at614 := at614 p rules.store
  at61e := at61e p
  at622 := at622 p rules.logic
  at625 := at625 p rules.branch
  at627 := at627 p
  at62b := at62b p rules.regMove
  at62f := at62f p rules.alu
  at633 := at633 p
  at637 := at637 p rules.call
  at63c := at63c p
  at640 := at640 p rules.load
  at647 := at647 p rules.load
  at64e := at64e p rules.regMove
  at651 := at651 p rules.logic
  at654 := at654 p rules.regMove
  at657 := at657 p rules.logic
  at65a := at65a p rules.regMove
  at65f := at65f p rules.logic
  at662 := at662 p rules.logic
  at665 := at665 p rules.alu

private theorem blockChecksum (rules : Steps) (p : Horizon r k t) : SenderChecksumSites r t where
  at668 := at668 p rules.alu
  at66a := at66a p rules.alu
  at66d := at66d p rules.alu
  at670 := at670 p rules.alu
  at673 := at673 p rules.regMove
  at678 := at678 p rules.extend
  at67e := at67e p rules.logic
  at682 := at682 p rules.regMove
  at685 := at685 p rules.alu
  at687 := at687 p rules.regMove
  at68b := at68b p rules.alu
  at68f := at68f p rules.alu
  at692 := at692 p rules.regMove
  at695 := at695 p rules.branch
  at697 := at697 p rules.logic
  at69a := at69a p rules.branch
  at69c := at69c p rules.extend
  at6a2 := at6a2 p rules.logic
  at6a5 := at6a5 p rules.alu
  at6a7 := at6a7 p rules.alu
  at6ac := at6ac p rules.branch
  at6ae := at6ae p rules.regMove
  at6b3 := at6b3 p rules.regMove
  at6b5 := at6b5 p rules.logic
  at6b8 := at6b8 p rules.logic
  at6ba := at6ba p rules.alu
  at6bc := at6bc p rules.alu
  at6be := at6be p rules.branch
  at6c0 := at6c0 p rules.logic
  at6c2 := at6c2 p rules.logic
  at6c6 := at6c6 p rules.store
  at6cd := at6cd p rules.logic
  at6cf := at6cf p rules.regMove
  at6d6 := at6d6 p rules.logic
  at6d9 := at6d9 p rules.branch

private theorem blockExit (rules : Steps) (p : Horizon r k t) : SenderExitSites r t where
  at6db := at6db p rules.call
  at6e0 := at6e0 p rules.logic
  at6e2 := at6e2 p rules.branch
  at6e4 := at6e4 p rules.regMove
  at6e9 := at6e9 p rules.regMove
  at6ec := at6ec p rules.regMove
  at6ef := at6ef p rules.call
  at6f4 := at6f4 p rules.alu
  at6f7 := at6f7 p rules.branch
  at6f9 := at6f9 p rules.alu
  at6ff := at6ff p rules.branch
  at701 := at701 p rules.alu
  at703 := at703 p rules.alu
  at707 := at707 p rules.branch
  at709 := at709 p rules.alu
  at70d := at70d p rules.branch
  at70f := at70f p rules.writeAlu
  at716 := at716 p rules.regMove
  at71d := at71d p rules.jump
  at722 := at722 p rules.writeAlu
  at729 := at729 p
  at72d := at72d p rules.writeAlu
  at734 := at734 p rules.logic
  at736 := at736 p rules.alu
  at73a := at73a p rules.stack
  at73b := at73b p rules.stack
  at73d := at73d p rules.stack
  at73f := at73f p rules.stack
  at741 := at741 p rules.stack
  at743 := at743 p rules.stack
  at744 := at744 p rules.ret
  at745 := at745 p rules.regMove
  at74c := at74c p rules.jump
  at751 := at751 p rules.regMove
  at758 := at758 p rules.jump

theorem range (rules : Steps) (p : Horizon r k t) : SiteRange r t 0x3f4 0x75d :=
  (((blockEntry rules p).range.join (blockHeader rules p).range).join
    (blockIp rules p).range).join
  (((blockTcp rules p).range.join (blockChecksum rules p).range).join
    (blockExit rules p).range)

end Sender

theorem sendSitesOfForms (rules : Sender.Steps) : SendSites := by
  intro r k t i p _ lo hi
  exact Sender.range rules p i lo hi

end JobChannel.HTTPS.Agent.ServiceElf.Transport
