import Harness.Proofs.HighPC4490Control
import Harness.Proofs.HighPC4490Memory
import Harness.Proofs.HighPC4490Reg

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490
open _root_.Harness.Proofs.ProcessSlotTransport

theorem sitesOfRules (move : RegMove.Replay) (alu : RegAluTransport)
    (logic : RegLogicTransport) (cond : CondTransport) (jump : JumpTransport)
    (stack : StackTransport) (call : SlotTransportFor callForm) (ret : RetTransport)
    (word : MovLoadTransport) (load : LoadTransport) (store : StoreTransport)
    (read : ReadAlu.Transport) : Sites := by
  intro r k t p _
  exact Starts.range ⟨moveSites p move, aluSites p alu, logicSites p logic, condSites p cond,
    jumpSites p jump, stackSites p stack, callSites p call, retSites p ret,
    wordSites p word, loadSites p load, storeSites p store, readSites p read⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490
