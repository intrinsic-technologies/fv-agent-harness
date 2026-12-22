import Harness.Proofs.ProcessTransportBioSites
import Harness.Proofs.ProcessTransportBioStackSites
import Harness.Proofs.ProcessTransportBioRegisterSites
import Harness.Proofs.ProcessTransportBioMoveSites
import Harness.Proofs.ProcessTransportBioJumpSites
import Harness.Proofs.ProcessTransportBioMemorySites
import Harness.Proofs.ProcessTransportBioXport

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem xportSendBody {r : KernelRun} {k t : Nat} (load : LoadForms) (update : WriteAluStep) (alu : RegAluSteps)
    (logic : RegLogicSteps) (move : RegMove.Transport) (condition : CondStep)
    (wide : JccRel32Step) (branch : JccRel8Step) (jump : JmpRel8Step)
    (call : CallRelStep) (ret : RetStep) (stack : StackStep)
    (p : Horizon r k t) : XportSendSteps r t where
  atc22 := Bio.sitec22 p load
  atc28 := Bio.sitec28 p alu
  atc2b := Bio.sitec2b p move
  atc32 := Bio.sitec32 p alu
  atc35 := Bio.sitec35 p wide
  atc3b := Bio.sitec3b p stack
  atc3c := Bio.sitec3c p
  atc3f := Bio.sitec3f p stack
  atc41 := Bio.sitec41 p stack
  atc43 := Bio.sitec43 p stack
  atc45 := Bio.sitec45 p stack
  atc47 := Bio.sitec47 p stack
  atc48 := Bio.sitec48 p stack
  atc49 := Bio.sitec49 p
  atc4c := Bio.sitec4c p logic
  atc4f := Bio.sitec4f p wide
  atc55 := Bio.sitec55 p
  atc58 := Bio.sitec58 p
  atc5f := Bio.sitec5f p logic
  atc62 := Bio.sitec62 p move
  atc69 := Bio.sitec69 p move
  atc6e := Bio.sitec6e p alu
  atc71 := Bio.sitec71 p
  atc74 := Bio.sitec74 p alu
  atc77 := Bio.sitec77 p alu
  atc7a := Bio.sitec7a p condition
  atc7e := Bio.sitec7e p
  atc81 := Bio.sitec81 p alu
  atc84 := Bio.sitec84 p
  atc87 := Bio.sitec87 p move
  atc8b := Bio.sitec8b p
  atc8e := Bio.sitec8e p call
  atc93 := Bio.sitec93 p update
  atc9a := Bio.sitec9a p call
  atc9f := Bio.sitec9f p logic
  atca1 := Bio.siteca1 p branch
  atca3 := Bio.siteca3 p alu
  atca6 := Bio.siteca6 p
  atcad := Bio.sitecad p alu
  atcb4 := Bio.sitecb4 p branch
  atcb6 := Bio.sitecb6 p call
  atcbb := Bio.sitecbb p logic
  atcbd := Bio.sitecbd p branch
  atcbf := Bio.sitecbf p jump
  atcc1 := Bio.sitecc1 p alu
  atcc4 := Bio.sitecc4 p
  atcc7 := Bio.sitecc7 p
  atcca := Bio.sitecca p branch
  atccc := Bio.siteccc p
  atccf := Bio.siteccf p jump
  atcd1 := Bio.sitecd1 p move
  atcd8 := Bio.sitecd8 p jump
  atcda := Bio.sitecda p logic
  atcdc := Bio.sitecdc p alu
  atce0 := Bio.sitece0 p stack
  atce1 := Bio.sitece1 p stack
  atce3 := Bio.sitece3 p stack
  atce5 := Bio.sitece5 p stack
  atce7 := Bio.sitece7 p stack
  atce9 := Bio.sitece9 p stack
  atcea := Bio.sitecea p ret

theorem xportSendOfSteps (load : LoadForms) (update : WriteAluStep) (alu : RegAluSteps)
    (logic : RegLogicSteps) (move : RegMove.Transport) (condition : CondStep)
    (wide : JccRel32Step) (branch : JccRel8Step) (jump : JmpRel8Step)
    (call : CallRelStep) (ret : RetStep) (stack : StackStep) : XportSendSites := by
  intro r k t i p _ lo hi
  exact (xportSendBody load update alu logic move condition wide branch jump call ret stack p).range i lo hi

end JobChannel.HTTPS.Agent.ServiceElf.Transport
