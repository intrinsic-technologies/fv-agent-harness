import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ServiceElfClockAsk
import Harness.Proofs.ProcessTransportSendArgs

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

structure Preserved (z z' : Socket) : Prop where
  seed : z'.seed = z.seed
  input : z'.input = z.input
  prior : z'.prior = z.prior
  pending : z'.q.pending = z.q.pending

variable {z z' z'' : Socket}

theorem Preserved.refl (z : Socket) : Preserved z z := ⟨rfl,rfl,rfl,rfl⟩

theorem Preserved.trans (h : Preserved z z') (k : Preserved z' z'') : Preserved z z'' :=
  ⟨k.seed.trans h.seed,k.input.trans h.input,k.prior.trans h.prior,k.pending.trans h.pending⟩

theorem Preserved.ack (z : Socket) (v : UInt32) : Preserved z (onAck z v) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (z.q.ack v).pending = z.q.pending
  unfold JobChannel.Network.TCP.Queue.ack
  by_cases skip : JobChannel.Network.TCP.distance z.q.una v = 0 ∨
      z.q.flight < JobChannel.Network.TCP.distance z.q.una v
  · rw [ite_eq_left skip]
  · rw [ite_eq_right skip] <;> rfl

theorem Preserved.poll (cfg : FilterConfig) (z : Socket)
    (e : _root_.Harness.Proofs.Headline.Transport.Poll) :
    Preserved z (pollOnce cfg z e) := by
  cases e with
  | accepted v => exact .ack z v
  | reply _ _ => exact ⟨rfl,rfl,rfl,rfl⟩
  | timeout => exact ⟨rfl,rfl,rfl,rfl⟩

theorem Preserved.push (cfg : FilterConfig) (z : Socket) (p : Peer) :
    Preserved z (_root_.Harness.Proofs.Headline.Transport.push cfg z p) :=
  ⟨rfl,rfl,rfl,rfl⟩

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig}

structure Writes (s t : X86.State σ) (top depth : Nat) : Prop where
  change : Binary.Change s t 0x10002e000 top
  gap : ∀ x : Word, 0x100060128 ≤ x.toNat → x.toNat + depth < top →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x
  guard : ∀ x : Word, ((0x10002e010 ≤ x.toNat ∧ x.toNat < 0x10002e078) ∨
      (0x100060118 ≤ x.toNat ∧ x.toNat < 0x100060128)) →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

structure Online (s t : X86.State σ) (j : Nat) (vs : List Word)
    (cfg : FilterConfig) (z z' : Socket) : Prop where
  frame : Fr t j 0 vs
  sp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  writes : Writes s t (stackPtr s).toNat 280
  same : Preserved z z'
  access : GlobalAccess t
  route : SendRoute t cfg
  socket : SocketAt t z'
  peer : ∃ p, PeerAt t p
  online : z'.phase = .online
  reach : Reach cfg z'
  failed : (dword t 0).msb = true → memLoad t.external Global.state 32 = 4
  dead : memLoad s.external Global.state 32 = 4 → memLoad t.external Global.state 32 = 4

structure Opening (s t : X86.State σ) (vs : List Word)
    (cfg : FilterConfig) (z z' : Socket) : Prop where
  frame : Fr t 0x3b1 0 vs
  sp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  writes : Writes s t (stackPtr s).toNat 280
  same : Preserved z z'
  reach : Reach cfg z'
  phase : z'.phase = .sentSyn ∨ z'.phase = .online
  access : GlobalAccess t
  route : SendRoute t cfg
  socket : (dword t 0).msb = false → SocketAt t z'
  size : (dword t 0).msb = false → (memLoad t.external Global.rcv_len 64).toNat ≤ 65536
  peer : (dword t 0).msb = false → z'.phase = .online → ∃ p, PeerAt t p

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
