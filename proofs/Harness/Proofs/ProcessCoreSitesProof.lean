import Harness.Proofs.ProcessCoreSitesAssembly
import Harness.Proofs.ProcessCoreSitesJump
import Harness.Proofs.ProcessCoreSitesStack
import Harness.Proofs.ProcessCoreSitesMemory
import Harness.Proofs.ProcessCoreSitesMove
import Harness.Proofs.ProcessCoreSitesAlu
import Harness.Proofs.ProcessCoreSitesLogic
import Harness.Proofs.ProcessCoreSitesMisc
import Harness.Proofs.ProcessSlotWord

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites
open _root_.Harness.Proofs.ProcessSlotTransport

theorem proof (jump : JumpTransport) (stack : StackTransport)
    (call : CallRelStep) (ret : RetTransport)
    (loads : LoadTransport) (stores : StoreTransport)
    (ext : ExtendTransport) (cmp : ReadAlu.Transport)
    (move : RegMove.Replay) (alu : RegAluTransport) (borrow : RegSbbTransport)
    (logic : RegLogicTransport) (conds : CondTransport) (misc : MiscTransport) :
    ControllerSites :=
  controllerSites (Branches.jumpSites jump) (Stack.stackSitesDirect stack call ret)
    (Memory.memorySites loads stores movLoadTransport movStoreTransport ext cmp)
    (Moves.moveSites move) (Arithmetic.aluSites alu borrow)
    (Logic.logicSites logic conds) (miscSites misc)

end JobChannel.HTTPS.Agent.ProcessCore.Sites
