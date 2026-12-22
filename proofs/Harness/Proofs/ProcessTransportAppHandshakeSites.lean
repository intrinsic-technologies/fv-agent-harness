import Harness.Proofs.ProcessTransportAppHandshakeRegisters
import Harness.Proofs.ProcessTransportAppHandshakeControl
import Harness.Proofs.ProcessTransportAppHandshakeMemory
import Harness.Proofs.ProcessTransportAppHandshakeExit
import Harness.Proofs.ProcessTransportAppHandshakeTable

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

open AppHandshake in
theorem handshakeSitesOfForms
    (logic : RegLogicSteps) (move : RegMove.Transport) (alu : RegAluSteps)
    (call : CallRelStep) (br : JccRel8Step) (near : JccRel32Step) (jump : JmpRel8Step)
    (store : StoreSteps) (cmp : ReadAlu.CmpR64M64) (version : ReadAlu.CmpM32Imm32)
    (pop : StackStep) (ret : RetStep) : HandshakeSites := by
  intro r k t p _
  apply AppHandshake.Sites.range
  exact ⟨site1568 p logic, site156a p near, site1570 p store, site1577 p move,
    site157e p call, site1583 p logic, site1585 p br, site1587 p call,
    site158c p logic, site158f p br, site1591 p cmp, site1598 p br,
    site159a p cmp, site15a1 p br, site15a3 p version, site15ad p br,
    site15af p move, site15b6 p call, site15bb p logic, site15bd p br,
    site15bf p move, site15c6 p call, site15cb p logic, site15ce p br,
    site15d0 p move, site15d7 p call, site15dc p logic, site15df p br,
    site15e1 p move, site15e8 p move, site15eb p call, site15f0 p logic,
    site15f2 p br, site15f4 p store, site15fb p move, site1600 p jump,
    site1602 p logic, site1604 p move, site1606 p alu, site160a p pop,
    site160b p pop, site160d p pop, site160f p pop, site1611 p pop,
    site1613 p pop, site1614 p ret⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
