import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Network.TCP JobChannel.Broker.Linked
open _root_.Harness.Proofs.Headline.Transport
open Global

def OutsideSender (lo hi : Nat) : Prop :=
  (Global.iss.toNat + 4 ≤ lo ∨ hi ≤ lport.toNat) ∧
  (snd_len.toNat + 8 ≤ lo ∨ hi ≤ snd_len.toNat) ∧
  (snd_una.toNat + 4 ≤ lo ∨ hi ≤ snd_nxt.toNat) ∧
  (Global.state.toNat + 4 ≤ lo ∨ hi ≤ Global.state.toNat) ∧
  (net_stats.toNat + 8 ≤ lo ∨ hi ≤ net_stats.toNat) ∧
  (sndbuf.toNat + capacity ≤ lo ∨ hi ≤ sndbuf.toNat)

instance (lo hi : Nat) : Decidable (OutsideSender lo hi) := by
  unfold OutsideSender
  infer_instance

theorem OutsideSender.above {lo hi : Nat} (start : rcvbuf.toNat ≤ lo) : OutsideSender lo hi := by
  unfold OutsideSender
  exact ⟨.inl (Nat.le_trans (by decide) start),.inl (Nat.le_trans (by decide) start),
    .inl (Nat.le_trans (by decide) start),.inl (Nat.le_trans (by decide) start),
    .inl (Nat.le_trans (by decide) start),.inl start⟩

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {z : Socket} {lo hi : Nat}

theorem SocketAt.keep (h : SocketAt s z) (cap : z.q.buf.length ≤ capacity)
    (d : Binary.Change s t lo hi) (off : OutsideSender lo hi) : SocketAt t z := by
  obtain ⟨seed,len,seq,flag,tx,buf⟩ := off
  have order : lport.toNat + 2 ≤ Global.iss.toNat := by decide
  have queues {q : Queue} (a : QueueAt s q) (fit : q.buf.length ≤ capacity) : QueueAt t q :=
    a.keep fit d len seq (by omega)
  have port : lport.toNat + 2 ≤ lo ∨ hi ≤ lport.toNat := by omega
  have number : Global.iss.toNat + 4 ≤ lo ∨ hi ≤ Global.iss.toNat := by omega
  refine ⟨(loadAcross (x := net_stats) (bits := 64) d (by decide) tx).trans h.tx,?_,
    fun a => (loadAcross (x := lport) (bits := 16) d (by decide) port).trans (h.port a),
    fun a => (loadAcross (x := Global.iss) (bits := 32) d (by decide) number).trans (h.iss a),
    fun a => queues (h.syn a) (Nat.zero_le _),fun a => queues (h.queue a) cap⟩
  unfold StateAt
  rw [loadAcross (x := Global.state) (bits := 32) d (by decide) flag]
  exact h.state

end JobChannel.HTTPS.Agent.ServiceElf.Transport
