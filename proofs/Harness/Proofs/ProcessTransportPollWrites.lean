import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP
open _root_.Harness.Proofs.Headline.Transport
open Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {lo hi top base : Nat}

def AckRange (top base x : Nat) : Prop :=
  (0x10002f2a0 ≤ x ∧ x < 0x10002f2a8) ∨
  (0x10002f2c0 ≤ x ∧ x < 0x10002f2c4) ∨
  (0x10002f2c8 ≤ x ∧ x < 0x10002f2d8) ∨
  (0x10002f320 ≤ x ∧ x < 0x10004f320) ∨
  (0x100060110 ≤ x ∧ x < 0x100060118) ∨
  (floor ≤ x ∧ base ≤ x ∧ x < top)

structure AckWrites (s t : X86.State σ) (top base : Nat) : Prop where
  change : Binary.Change s t 0x10002f2a0 top
  other : ∀ x : Word, ¬ AckRange top base x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem AckWrites.ofChange (d : Binary.Change s t lo hi) (high : floor ≤ top)
    (inside : ∀ x, lo ≤ x → x < hi → AckRange top base x) : AckWrites s t top base := by
  have other : ∀ x : Word, ¬ AckRange top base x.toNat →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x := by
    intro x off
    apply d.other
    by_cases h : x.toNat < lo ∨ hi ≤ x.toNat
    · exact h
    exact False.elim (off (inside x.toNat (by omega) (by omega)))
  refine ⟨⟨d.rights,fun x out => other x ?_⟩,other⟩
  unfold AckRange floor
  unfold floor at high
  omega

theorem AckWrites.stack (d : Binary.Change s t lo hi) (high : floor ≤ lo) (le : hi ≤ top)
    (space : floor ≤ top) (bound : base ≤ lo) : AckWrites s t top base :=
  ofChange d space (by unfold AckRange; intros; omega)

theorem AckWrites.still (e : t.external = s.external) : AckWrites s t top base :=
  ⟨.still e,by intro x _; rw [e]⟩

theorem AckWrites.join (a : AckWrites s t top base) (b : AckWrites t u top base) : AckWrites s u top base :=
  ⟨a.change.then b.change,fun x off => (b.other x off).trans (a.other x off)⟩

def AckOutside (x : Word) (n : Nat) : Prop :=
  x.toNat + n ≤ 0x10002f2a0 ∨
  (0x10002f2a8 ≤ x.toNat ∧ x.toNat + n ≤ 0x10002f2c0) ∨
  (0x10002f2c4 ≤ x.toNat ∧ x.toNat + n ≤ 0x10002f2c8) ∨
  (0x10002f2d8 ≤ x.toNat ∧ x.toNat + n ≤ 0x10002f320) ∨
  (0x10004f320 ≤ x.toNat ∧ x.toNat + n ≤ 0x100060110) ∨
  (0x100060118 ≤ x.toNat ∧ x.toNat + n ≤ floor)

instance (x : Word) (n : Nat) : Decidable (AckOutside x n) := by
  unfold AckOutside
  infer_instance

theorem AckWrites.load (d : AckWrites s t top base) (x : Word) (bits : Nat)
    (outside : AckOutside x (bits/8)) :
    memLoad t.external x bits = memLoad s.external x bits := by
  apply memLoad_congr
  intro i hi
  have le : i < bits/8 := hi
  unfold memByte
  rw [d.other]
  unfold AckOutside floor at outside
  unfold AckRange floor
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem AckWrites.peer {p : Peer} (d : AckWrites s t top base) (h : PeerAt s p) : PeerAt t p := by
  have len := d.load rcv_len 64 (by decide)
  exact ⟨(d.load rcv_nxt 32 (by decide)).trans h.rcvNxt,
    by rw [len]; exact h.size,by rw [len]; exact h.window,
    (d.load peer_mss 16 (by decide)).trans h.mss,h.pos,h.bound,
    (d.load peer_wnd 32 (by decide)).trans h.wnd⟩

theorem AckWrites.socket {z : Socket} (d : AckWrites s t top base)
    (h : SocketAt s z) (online : z.phase = .online) (ack : UInt32)
    (q : QueueAt t (z.q.ack ack)) : SocketAt t (onAck z ack) := by
  refine ⟨(d.load net_stats 64 (by decide)).trans h.tx,?_,
    fun a => (d.load lport 16 (by decide)).trans (h.port a),
    fun a => (d.load iss 32 (by decide)).trans (h.iss a),?_,fun _ => q⟩
  · unfold StateAt
    rw [d.load Global.state 32 (by decide)]
    exact h.state
  · simp [onAck,online]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
