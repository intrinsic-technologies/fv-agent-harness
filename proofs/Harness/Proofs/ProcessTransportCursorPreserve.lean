import Harness.Proofs.ProcessTransportCursor

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Network.TCP JobChannel.Broker.Linked
open _root_.Harness.Spec.Headline (transportOwned transportDataEnd transportStateStart)
open _root_.Harness.Spec.ServiceSecurity (dataStart deadlineAddr)
open _root_.Harness.Proofs.Headline.Transport
open Global

variable {σ : Type} [PhysicalMemory σ] {s t u : X86.State σ}
    {q : Queue} {z : Socket} {p : Peer}

def SameTransport (s t : X86.State σ) : Prop :=
  ∀ x, transportOwned x → PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem SameTransport.trans (a : SameTransport s t) (b : SameTransport t u) :
    SameTransport s u :=
  fun x h => (b x h).trans (a x h)

def OwnedSpan (x : Word) (n : Nat) : Prop :=
  (dataStart ≤ x.toNat ∧ x.toNat + n ≤ transportDataEnd) ∨
  (transportStateStart ≤ x.toNat ∧ x.toNat + n ≤ deadlineAddr.toNat)

instance (x : Word) (n : Nat) : Decidable (OwnedSpan x n) := by
  unfold OwnedSpan
  infer_instance

theorem OwnedSpan.byte {x : Word} {n i : Nat} (h : OwnedSpan x n) (lt : i < n) :
    transportOwned (bump x i) := by
  have data : transportDataEnd ≤ 2^64 := by decide
  have limit : deadlineAddr.toNat ≤ 2^64 := by decide
  unfold OwnedSpan at h
  unfold transportOwned
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem SameTransport.load (h : SameTransport s t) (x : Word) (bits : Nat)
    (ok : OwnedSpan x (bits/8)) : memLoad t.external x bits = memLoad s.external x bits := by
  apply memLoad_congr
  intro i hi
  unfold memByte
  have eq := h _ (ok.byte hi)
  unfold bump at eq
  rw [eq]

theorem QueueAt.preserve (h : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (same : SameTransport s t) : QueueAt t q := by
  refine ⟨(same.load snd_una 32 (by decide)).trans h.una,
    (same.load snd_nxt 32 (by decide)).trans h.nxt,
    (same.load snd_len 64 (by decide)).trans h.len,?_⟩
  exact h.buf.kept cap (fun _ lt => same _ ((show OwnedSpan sndbuf capacity by decide).byte lt))

theorem PeerAt.preserve (h : PeerAt s p) (same : SameTransport s t) : PeerAt t p := by
  have len := same.load rcv_len 64 (by decide)
  exact ⟨(same.load rcv_nxt 32 (by decide)).trans h.rcvNxt,
    by rw [len]; exact h.size, by rw [len]; exact h.window,
    (same.load peer_mss 16 (by decide)).trans h.mss,h.pos,h.bound,
    (same.load peer_wnd 32 (by decide)).trans h.wnd⟩

theorem SocketAt.preserve (h : SocketAt s z) (cap : z.q.buf.length ≤ capacity)
    (same : SameTransport s t) : SocketAt t z := by
  refine ⟨(same.load net_stats 64 (by decide)).trans h.tx,?_,
    fun a => (same.load lport 16 (by decide)).trans (h.port a),
    fun a => (same.load Global.iss 32 (by decide)).trans (h.iss a),
    fun a => (h.syn a).preserve (Nat.zero_le _) same,
    fun a => (h.queue a).preserve cap same⟩
  unfold StateAt
  rw [same.load Global.state 32 (by decide)]
  exact h.state

variable [Bindings] [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {lo hi : Nat}

theorem SameTransport.of_change (d : Binary.Change s t lo hi)
    (first : transportDataEnd ≤ lo ∨ hi ≤ dataStart)
    (second : deadlineAddr.toNat ≤ lo ∨ hi ≤ transportStateStart) :
    SameTransport s t := by
  intro x hx
  apply d.other
  unfold transportOwned at hx
  omega

theorem SameTransport.above (d : Binary.Change s t lo hi) (ok : deadlineAddr.toNat ≤ lo) :
    SameTransport s t :=
  of_change d (.inl (Nat.le_trans (by decide) ok)) (.inl ok)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
