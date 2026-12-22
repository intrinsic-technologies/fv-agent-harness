import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.ProcessTransportPollDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Broker.Linked
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s root : Slot.CPU} {i d count : Nat} {vs : List CoreTransfer.Word}
    {z₀ z : Socket} {cfg : FilterConfig}

theorem Here.journalTarget (h : Here root s i d vs)
    (target : JournalTarget (pcAt i) := by decide) : JournalTarget s.RIP := by
  obtain ⟨_,_,_,frame⟩ := h.frame
  rw [frame.rip]
  exact target

theorem Failed.journalTarget (h : Failed root s cfg z₀ z d vs) : JournalTarget s.RIP :=
  h.here.journalTarget

theorem ReadyReply.journalTarget (h : ReadyReply root s cfg z₀ z d count vs) :
    JournalTarget s.RIP := h.here.journalTarget

theorem Point.journalTarget (h : Point root s cfg z₀ z i d vs)
    (target : JournalTarget (pcAt i) := by decide) : JournalTarget s.RIP :=
  h.here.journalTarget target

theorem Round.journalTarget (q : Round root s cfg z₀ z i d count vs)
    (target : JournalTarget (pcAt i) := by decide) : JournalTarget s.RIP :=
  q.here.journalTarget target

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
