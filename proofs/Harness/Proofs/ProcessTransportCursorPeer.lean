import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Broker.Linked
open _root_.Harness.Proofs.Headline.Transport
open Global

def OutsidePeer (lo hi : Nat) : Prop :=
  (rcv_nxt.toNat + 4 ≤ lo ∨ hi ≤ rcv_nxt.toNat) ∧
  (rcv_len.toNat + 8 ≤ lo ∨ hi ≤ rcv_len.toNat) ∧
  (peer_mss.toNat + 2 ≤ lo ∨ hi ≤ peer_mss.toNat) ∧
  (peer_wnd.toNat + 4 ≤ lo ∨ hi ≤ peer_wnd.toNat)

instance (lo hi : Nat) : Decidable (OutsidePeer lo hi) := by
  unfold OutsidePeer
  infer_instance

theorem OutsidePeer.enqueue {lo hi : Nat} (start : sndbuf.toNat ≤ lo) (stop : hi ≤ rcvbuf.toNat) :
    OutsidePeer lo hi :=
  ⟨.inr (Nat.le_trans stop (by decide)),.inl (Nat.le_trans (by decide) start),
   .inl (Nat.le_trans (by decide) start),.inl (Nat.le_trans (by decide) start)⟩

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {p : Peer} {lo hi : Nat}

theorem PeerAt.keep (h : PeerAt s p) (d : Binary.Change s t lo hi)
    (off : OutsidePeer lo hi) : PeerAt t p := by
  obtain ⟨nxt,size,mss,wnd⟩ := off
  have len := loadAcross (x := rcv_len) (bits := 64) d (by decide) size
  exact ⟨(loadAcross (x := rcv_nxt) (bits := 32) d (by decide) nxt).trans h.rcvNxt,
    by rw [len]; exact h.size,by rw [len]; exact h.window,
    (loadAcross (x := peer_mss) (bits := 16) d (by decide) mss).trans h.mss,
    h.pos,h.bound,(loadAcross (x := peer_wnd) (bits := 32) d (by decide) wnd).trans h.wnd⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
