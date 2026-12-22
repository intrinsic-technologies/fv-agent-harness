import Harness.Proofs.ServiceSecurePolicy
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

theorem arenaStack (ch : Binary.Change s t i j) (low : globalEnd ≤ i)
    (z : ZeroArena s.external) : ZeroArena t.external := by
  intro r lt
  rw [ch.other]
  · exact z _ lt
  left
  rw [bump,BitVec.toNat_add_of_lt] <;>
    simp only [show arenaAddr.toNat = 0x100060130 by rfl,BitVec.toNat_ofNat] <;>
    unfold arenaSize at lt <;> unfold globalEnd at low <;> omega

theorem arenaPush [Separate σ] (p : Point s i (n+1) vs) (h : Pushed s t j v)
    (z : ZeroArena s.external) : ZeroArena t.external := by
  obtain ⟨q,_⟩ := p.push h
  have m := Binary.store h.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← h.sp] at m
  exact arenaStack m q.top z

end JobChannel.HTTPS.Agent.ServiceElf.Secure
