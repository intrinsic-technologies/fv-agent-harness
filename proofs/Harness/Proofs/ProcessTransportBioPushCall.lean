import Harness.Proofs.ProcessTransportBioPush
import Harness.Proofs.ProcessTransportPush
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t : Nat} {cfg : FilterConfig}

theorem Callee.push (p : Horizon r k t) (run : Simulates r k t)
    (view : ViewAt r k t) (ret : SendReturns r t) :
    Callee r k t cfg 0xceb 0xc9f := by
  apply Callee.ofPush
  intro n s z peer link frame access route socket remote online _
  rcases link.pushOnline (d := 0) (j := 0xc9f) (vs := []) p run view
      (p.dispatches view) ret frame access route socket remote online (by decide) (by decide)
    with done | ⟨m,u,z',lt,next,post,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,z',Nat.le_of_lt lt,next,post,quiet⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
