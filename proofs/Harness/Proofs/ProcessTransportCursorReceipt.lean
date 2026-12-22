import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessWireResult

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem Horizon.sendReturns {r : KernelRun} {k t : Nat} (p : Horizon r k t)
    (tail : Kernel.Proofs.Direct.ProcessSwitch.AnswerReturns r.world r.env r.signals r.initial) :
    SendReturns r t := by
  intro j l next bound call num size
  exact _root_.Harness.Proofs.ProcessWire.returned p.kernel tail p.cov next bound call num size

end JobChannel.HTTPS.Agent.ServiceElf.Transport
