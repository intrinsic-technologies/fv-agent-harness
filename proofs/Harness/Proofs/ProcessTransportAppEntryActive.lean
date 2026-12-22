import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual

theorem ActiveSetup.arena {r : KernelRun} {k i t : Nat}
    (h : ActiveSetup r k i) (_run : ServiceTrace.Run r k t) (_hi : i ≤ t) :
    ArenaBefore r k i := h.1

end JobChannel.HTTPS.Agent.ServiceElf.Transport
