import Harness.Proofs.HighPC18e5PageWords
import Harness.Proofs.HighPC18e5PageKey
import Harness.Proofs.HighPC18e5PageWipe
import Harness.Proofs.HighPC18e5PostStart
import Harness.Proofs.HighPC18e5PostFinish
import Harness.Proofs.ProcessSlotWord

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
open _root_.Harness.Proofs.ProcessSlotTransport

theorem sitesOfTransport
    (moves : RegMove.Replay) (logic : RegLogicTransport) (alu : RegAluTransport)
    (branch : JumpTransport) (cond : CondTransport)
    (loads : LoadTransport) (stores : StoreTransport) (reads : ReadAlu.Transport) (stack : StackTransport)
    (calls : SlotTransportFor callForm) (returns : RetTransport) : Sites := by
  intro r k t p _
  exact (SiteRange.join (SiteRange.join (validatePage p moves logic alu branch cond loads stores reads)
          (prepareTokenRead p moves logic alu branch stores reads stack))
        (SiteRange.join (validateToken p moves logic alu branch loads stores returns)
          (SiteRange.join (postStart p moves logic alu branch loads stores movStoreTransport stack calls)
            (postFinish p moves logic alu branch movLoadTransport reads stack calls returns))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
