import Harness.Proofs.ProcessTransportHighSysWriteSpec
import Harness.Proofs.ProcessTransportHighSysPipe

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem writeQuiet : WriteQuiet := by
  intro r start j stop p s req wr retry gap i lo hi call
  rw [retry.issueTime gap lo hi call,req.numberAt retry.here,wr]
  decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
