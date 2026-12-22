import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollOnlineData
import Harness.Proofs.ProcessTransportPollProtectedData

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i n count : Nat} {vs : List Word}

theorem dataChoice [Separate σ] [StackModel σ]
    (h : Round root s cfg z₀ z 0x9f4 n count vs) (online : z.phase = .online)
    (packet : Payload (gpr s 10) (gpr s 13) (gpr s 15)) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Round root t cfg z₀ z 0x9b1 n count vs ∨
      ReadyReply root t cfg z₀ z n count vs) := by
  obtain ⟨p,params⟩ := h.peer online
  obtain ⟨t,skip|⟨send,seq⟩⟩ := packetResponse h.here h.access h.socket h.reach online params packet
  · exact ⟨t,skip.walk,.inl (h.afterData skip.forget)⟩
  · exact ⟨t,send.walk,.inr ((h.afterData send.forget).reply online seq)⟩

theorem ackChoice (h : Round root s cfg z₀ z 0x9c3 n count vs) (packet : PacketAt s) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Round root t cfg z₀ z 0x9b1 n count vs ∨
      Round root t cfg z₀ z 0x9c8 n count vs ∧ PacketAt t) := by
  obtain ⟨t,path,g⟩ := ackFlag h.pos
  have keep : Keep s t [] := fun r _ => congrFun g r
  rcases path with skip | next
  · exact ⟨t,skip.pollNet,.inl (h.forward skip.toProtectedPath.pollPath keep)⟩
  · exact ⟨t,next.pollNet,.inr ⟨h.forward next.toProtectedPath.pollPath keep,packet.keep keep⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
