import Harness.Proofs.ServiceStepsAccess
import Harness.Proofs.ServiceMainSupply
import Harness.Spec.Service.Main
import Harness.Proofs.ServiceStepsFlow
import Harness.Proofs.ServiceHistoryMatch
import Harness.Proofs.ServiceHistoryReply
import Harness.Spec.Service.MainHeader
import Harness.Proofs.PipeCallEvents
import Harness.Proofs.ServiceDecodeResult

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging
open Secure
open Pipes (Tape)
variable {s t a b : CPU} {r : KernelRun} {k i j n l u v : Nat}
    {log : Tape} {env : Environment Mem} {p : Code.Port}
    {e : Secure.Event Mem} {es : List (Secure.Event Mem)}

theorem Installed.supplies (h : Installed r k s) (loads : Loads s.external.ram) :
    Code.Supplies s :=
  ⟨h.live.access,h.startAccess loads,h.live.input,h.live.line,(loads.parser h.live).output,
    loads.emptyInput,h.live.key.1,h.live.key.2,loads.cold.arena⟩

theorem bootKey (r : KernelRun) (k : Nat) :
    Code.launchKey (pageOf r k) (r.world.payload 3) = Main.bootKey r k := rfl

end JobChannel.HTTPS.Agent.ServiceElf.Slot
