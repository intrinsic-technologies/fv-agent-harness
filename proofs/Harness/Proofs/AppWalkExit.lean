import Harness.Proofs.Headline.ProcessWireJoinRoute
import Harness.Proofs.ServiceElfOpsMain

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ExitCall : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    Horizon r k t → ViewAt r k t → Dispatches r k t → Linked r k n t cfg z s →
    Http.Cpu.At s 0x1b → gpr s 0 = 25 → WireFromTls r t

theorem exitCall : ExitCall := by
  intro r k n t cfg z s p view dispatch link here number
  rcases link.issue p dispatch (codeAt here Ops.pinned1b) with done | ⟨m,_,lt,before,entry⟩
  · exact done
  have nr := before.toBoundary.number (i := 25) number
  rcases before.nonSend p entry (by rw [nr]; decide) with done | ⟨l,_,le,ret,_⟩
  · exact done
  have ended := view.exit 0 (k+m) (by omega) (by omega) entry.call nr
  exact False.elim (ended (k+l) ret.next.order (by omega) ret.next.stop ret.next.same)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
