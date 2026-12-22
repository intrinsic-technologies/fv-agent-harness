import Harness.Proofs.ProcessTransportBioJournalLoop
import Harness.Proofs.ProcessTransportPollJournalInterface
import Harness.Proofs.ProcessTransportJournalSendSpec
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k t : Nat} {cfg : FilterConfig}

theorem JournalCallee.push (issue : JournalPushOnline) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) :
    JournalCallee start r k t cfg 0xceb 0xc9f := by
  intro a s n z peer cut ptr bs rest used h link
  have st := h.state
  rcases issue (d := 0) (j := 0xc9f) (vs := []) link p run view (p.dispatches view)
      (h.fewer (by decide)) st.access st.route st.socket st.link st.pending.online
      (by decide) (by decide) (by decide) with done | ⟨m,u,z',lt,after,back,quiet⟩
  · exact .inl done
  obtain ⟨q,same,resume⟩ := h.pushed back
  exact .inr ⟨m,u,z',q,Nat.le_of_lt lt,after,quiet,same,resume⟩

theorem JournalCallee.poll (call : Poll.JournalOnlineCall r k t cfg) :
    JournalCallee start r k t cfg 0x75d 0xcbb := by
  intro a s n z peer cut ptr bs rest used h link
  have st := h.state
  rcases call (d := 0) (j := 0xcbb) (vs := []) link h.frame st.access st.route
      st.socket st.link st.pending.online (by decide) (by decide) (by decide) with
    done | ⟨m,u,z',lt,after,back,quiet⟩
  · exact .inl done
  obtain ⟨q,same,resume⟩ := h.online back
  exact .inr ⟨m,u,z',q,Nat.le_of_lt lt,after,quiet,same,resume⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
