import Harness.Proofs.ProcessTransportFormRecvAlu
import Harness.Proofs.ProcessTransportFormRecvAddress
import Harness.Proofs.ProcessTransportFormRecvJump
import Harness.Proofs.ProcessTransportFormRecvMemory
import Harness.Proofs.ProcessTransportFormRecvStack
import Harness.Proofs.ProcessTransportFormXportRecvMov
import Harness.Proofs.ProcessTransportFormXportRecvSites
import Harness.Proofs.ProcessTransportFormInitSites
import Harness.Proofs.ProcessTransportFormInitSpec
import Harness.Proofs.ProcessTransportRecvForms

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

structure RecvSite.Rules : Prop where
  alu : RegAluSteps
  logic : RegLogicSteps
  stack : StackStep
  call : CallRelStep
  jump : JumpTransport
  cond : CondStep
  mul : MulRegStep
  ret : RetStep
  load : LoadTransport
  store : StoreTransport
  load64 : MovLoadTransport
  store64 : MovStoreTransport
  move : RegMove.Transport

theorem initCallsSiteOf (call : CallRelStep) : InitCallsCoverage := by
  intro r k t i p _view lo hi
  have table : InitCallsSites r t := {
    at13d4 := RecvSite.at13d4 p
    at13db := RecvSite.at13db call p
    at13e0 := RecvSite.at13e0 p
    at13e7 := RecvSite.at13e7 call p
    at13ec := RecvSite.at13ec p
    at13f3 := RecvSite.at13f3 call p
  }
  intro j s u bytes h
  exact table.range i lo hi h

theorem initStreamSiteOf (logic : RegLogicSteps) (stack : StackStep) (jump : JumpTransport) : InitStreamCoverage := by
  intro r k t i p _view lo hi
  have table : InitStreamSites r t := {
    at1ebaa := RecvSite.at1ebaa stack p
    at1ebab := RecvSite.at1ebab p
    at1ebae := RecvSite.at1ebae p
    at1ebb3 := RecvSite.at1ebb3 logic p
    at1ebb5 := RecvSite.at1ebb5 stack p
    at1ebb6 := RecvSite.at1ebb6 jump p
  }
  intro j s u bytes h
  exact table.range i lo hi h

theorem initConfigSiteOf (logic : RegLogicSteps) (stack : StackStep) (jump : JumpTransport) : InitConfigCoverage := by
  intro r k t i p _view lo hi
  have table : InitConfigSites r t := {
    at1f26f := RecvSite.at1f26f stack p
    at1f270 := RecvSite.at1f270 p
    at1f273 := RecvSite.at1f273 p
    at1f278 := RecvSite.at1f278 logic p
    at1f27a := RecvSite.at1f27a stack p
    at1f27b := RecvSite.at1f27b jump p
  }
  intro j s u bytes h
  exact table.range i lo hi h

theorem initRootsSiteOf (logic : RegLogicSteps) (stack : StackStep) (jump : JumpTransport) : InitRootsCoverage := by
  intro r k t i p _view lo hi
  have table : InitRootsSites r t := {
    at260f5 := RecvSite.at260f5 stack p
    at260f6 := RecvSite.at260f6 p
    at260f9 := RecvSite.at260f9 p
    at260fe := RecvSite.at260fe logic p
    at26100 := RecvSite.at26100 stack p
    at26101 := RecvSite.at26101 jump p
  }
  intro j s u bytes h
  exact table.range i lo hi h

theorem xportRecvSiteOf (rules : RecvSite.Rules) : XportRecvCoverage := by
  intro r k t i p _view lo hi
  have table : XportRecvSites r t := {
    atddc := RecvSite.atddc rules.stack p
    atddd := RecvSite.atddd p
    atde0 := RecvSite.atde0 rules.stack p
    atde2 := RecvSite.atde2 rules.stack p
    atde4 := RecvSite.atde4 rules.stack p
    atde6 := RecvSite.atde6 rules.stack p
    atde7 := RecvSite.atde7 p
    atdea := RecvSite.atdea p
    atded := RecvSite.atded p
    atdf0 := RecvSite.atdf0 rules.call p
    atdf5 := RecvSite.atdf5 rules.mul p
    atdfc := RecvSite.atdfc rules.alu p
    atdff := RecvSite.atdff rules.move p
    ate06 := RecvSite.ate06 rules.load64 p
    ate0d := RecvSite.ate0d rules.logic p
    ate10 := RecvSite.ate10 rules.jump p
    ate12 := RecvSite.ate12 rules.load p
    ate18 := RecvSite.ate18 rules.alu p
    ate1b := RecvSite.ate1b rules.jump p
    ate21 := RecvSite.ate21 rules.logic p
    ate26 := RecvSite.ate26 rules.jump p
    ate2c := RecvSite.ate2c rules.call p
    ate31 := RecvSite.ate31 rules.logic p
    ate33 := RecvSite.ate33 rules.jump p
    ate39 := RecvSite.ate39 rules.call p
    ate3e := RecvSite.ate3e rules.alu p
    ate41 := RecvSite.ate41 rules.jump p
    ate43 := RecvSite.ate43 p
    ate4a := RecvSite.ate4a rules.store64 p
    ate51 := RecvSite.ate51 rules.jump p
    ate56 := RecvSite.ate56 rules.alu p
    ate59 := RecvSite.ate59 p
    ate5c := RecvSite.ate5c rules.cond p
    ate60 := RecvSite.ate60 rules.load64 p
    ate67 := RecvSite.ate67 rules.logic p
    ate6a := RecvSite.ate6a rules.jump p
    ate6c := RecvSite.ate6c rules.logic p
    ate6e := RecvSite.ate6e p
    ate75 := RecvSite.ate75 rules.move p
    ate78 := RecvSite.ate78 rules.move p
    ate7b := RecvSite.ate7b rules.load p
    ate7f := RecvSite.ate7f rules.store p
    ate83 := RecvSite.ate83 rules.alu p
    ate86 := RecvSite.ate86 rules.alu p
    ate89 := RecvSite.ate89 rules.jump p
    ate8b := RecvSite.ate8b rules.alu p
    ate8d := RecvSite.ate8d rules.move p
    ate90 := RecvSite.ate90 rules.store64 p
    ate97 := RecvSite.ate97 p
    ate9a := RecvSite.ate9a rules.alu p
    ate9d := RecvSite.ate9d rules.store64 p
    atea4 := RecvSite.atea4 rules.alu p
    ateaa := RecvSite.ateaa rules.alu p
    ateb0 := RecvSite.ateb0 rules.jump p
    ateb2 := RecvSite.ateb2 rules.alu p
    ateb9 := RecvSite.ateb9 rules.alu p
    atec0 := RecvSite.atec0 rules.jump p
    atec2 := RecvSite.atec2 rules.load p
    atec8 := RecvSite.atec8 p
    atecd := RecvSite.atecd rules.logic p
    atecf := RecvSite.atecf rules.logic p
    ated1 := RecvSite.ated1 rules.call p
    ated6 := RecvSite.ated6 rules.jump p
    ated8 := RecvSite.ated8 rules.logic p
    ateda := RecvSite.ateda p
    atedd := RecvSite.atedd rules.stack p
    atede := RecvSite.atede rules.stack p
    atee0 := RecvSite.atee0 rules.stack p
    atee2 := RecvSite.atee2 rules.stack p
    atee4 := RecvSite.atee4 rules.stack p
    atee5 := RecvSite.atee5 rules.ret p
  }
  intro j s u bytes h
  exact table.range i lo hi h

end JobChannel.HTTPS.Agent.ServiceElf.Transport
