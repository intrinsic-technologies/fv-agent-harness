import Harness.Proofs.ProcessTransportSendWrites
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {j : Nat} {vs : List Word}
    {cfg : FilterConfig} {ok : Bool}

structure SendStable (s t : X86.State σ) : Prop where
  port : memLoad t.external Global.lport 16 = memLoad s.external Global.lport 16
  iss : memLoad t.external Global.iss 32 = memLoad s.external Global.iss 32
  rcvLen : memLoad t.external Global.rcv_len 64 = memLoad s.external Global.rcv_len 64
  rcvNxt : memLoad t.external Global.rcv_nxt 32 = memLoad s.external Global.rcv_nxt 32
  queue : ∀ {q : Queue}, q.buf.length ≤ capacity → QueueAt s q → QueueAt t q
  peer : ∀ {p : Peer}, PeerAt s p → PeerAt t p

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem SendStable.join (h : SendStable s t) (g : SendStable t u) : SendStable s u :=
  ⟨g.port.trans h.port,g.iss.trans h.iss,g.rcvLen.trans h.rcvLen,g.rcvNxt.trans h.rcvNxt,
    fun bound a => g.queue bound (h.queue bound a),
    fun a => g.peer (h.peer a)⟩

structure SendResult (s t : X86.State σ) (j : Nat) (vs : List Word)
    (cfg : FilterConfig) (ok : Bool) : Prop extends SendStable s t where
  frame : Fr t j 0 vs
  sp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  writes : SendWrites s t (stackPtr s).toNat 152
  access : GlobalAccess t
  route : SendRoute t cfg
  status : gpr t 0 = if ok then 0 else 0xffffffff
  state : memLoad t.external Global.state 32 = if ok then memLoad s.external Global.state 32 else 4
  tx : memLoad t.external Global.net_stats 64 =
    if ok then memLoad s.external Global.net_stats 64 + 1 else memLoad s.external Global.net_stats 64

theorem SendResult.failed (h : SendResult s t j vs cfg ok) (neg : (dword t 0).msb = true) :
    memLoad t.external Global.state 32 = 4 := by
  rw [dword,h.status] at neg
  rw [h.state]
  cases ok
  · rfl
  · exact False.elim ((by decide : ¬ ((0 : Word).setWidth 32).msb = true) neg)

theorem SendResult.dead (h : SendResult s t j vs cfg ok)
    (old : memLoad s.external Global.state 32 = 4) : memLoad t.external Global.state 32 = 4 := by
  rw [h.state,old,ite_self]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
