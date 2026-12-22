import Harness.Proofs.ProcessTransportSendResult
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {j : Nat} {vs : List Word}
    {cfg : FilterConfig} {ok : Bool} {z : Socket}

theorem SendResult.online (h : SendResult s t j vs cfg ok) (st : StateAt s .online) :
    StateAt t .online := by
  change memLoad t.external Global.state 32 = 2 ∨
    memLoad t.external Global.state 32 = 3 ∨ memLoad t.external Global.state 32 = 4
  rw [h.state]
  cases ok
  · exact .inr (.inr rfl)
  · exact st

theorem SendResult.controlBound (h : SendResult s t j vs cfg ok)
    (cap : z.q.buf.length ≤ JobChannel.Network.TCP.capacity) (sock : SocketAt s z) (online : z.phase = .online)
    (ack : UInt32) (win : UInt16) (fin : Bool) :
    SocketAt t (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z ack win fin else z) := by
  have active : z.phase ≠ .idle := by rw [online]; decide
  have state := sock.state
  rw [online] at state
  have port := h.port.trans (sock.port active)
  have iss := h.iss.trans (sock.iss active)
  have queue := h.queue cap (sock.queue online)
  have tx := h.tx
  rw [sock.tx] at tx
  cases ok
  · change SocketAt t z
    refine ⟨tx,by rw [online]; exact h.online state,fun _ => port,fun _ => iss,?_,fun _ => queue⟩
    intro bad
    rw [online] at bad
    rcases bad with bad | bad <;> cases bad
  · change SocketAt t (_root_.Harness.Proofs.Headline.Transport.control cfg z ack win fin)
    refine ⟨?_,h.online state,fun _ => port,fun _ => iss,?_,fun _ => queue⟩
    · change memLoad t.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length + 1 at tx
      simp only [_root_.Harness.Proofs.Headline.Transport.control,List.length_append,List.length_cons,
        List.length_nil]
      exact tx.trans (BitVec.ofNat_add z.frames.length 1).symm
    · intro bad
      rcases bad with bad | bad <;> cases bad

theorem SendResult.control (h : SendResult s t j vs cfg ok)
    (reach : Reach cfg z) (sock : SocketAt s z) (online : z.phase = .online)
    (ack : UInt32) (win : UInt16) (fin : Bool) :
    SocketAt t (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z ack win fin else z) :=
  h.controlBound reach.tracked.valid.1 sock online ack win fin

end JobChannel.HTTPS.Agent.ServiceElf.Transport
