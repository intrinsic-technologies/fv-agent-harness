import Harness.Proofs.ServiceSecureSequence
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

namespace Setup
open ToolsArgs (LibLayout libSpill CStringAt)
variable [Separate σ] {ra x : Word} {bs : Bytes}

theorem spill (p : Point s i (n+1) vs) (m : t.external = libSpill s) :
    Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat := by
  have high := p.high
  have off : (8 : Word) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  have a : (pushAddr s).toNat = (stackPtr s).toNat-8 := BitVec.toNat_sub_of_le off
  unfold libSpill at m
  have ch := Binary.store m (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  exact ch.expand (by omega) (by change (pushAddr s).toNat+8 ≤ _; omega)

theorem lib (p : Point s i (n+1) (ra::vs)) (limit : ra.toNat < memoryLimit σ)
    (pin : c.found ServiceElf.image) : LibLayout c s := by
  have w := p.bank.room
  refine ⟨⟨?_,?_,by rw [p.bank.top]; exact limit⟩,w⟩
  · intro t e
    exact ServiceElf.slice_code (p.toFrame.next (spill p e) (by
      have := p.high
      have hi : globalEnd ≤ (stackPtr s).toNat-8 := by omega
      exact Nat.le_trans (by decide) hi)) pin
  · intro t e
    have ch := spill p e
    refine ⟨ch.read p.bank.free.2.2.1,?_,ch.read p.bank.used.1,ch.above (Nat.le_refl _) p.bank.used.1⟩
    rw [e,libSpill]
    exact memLoad_memStore_of_accessible _ _ rfl (by decide) _ w.mem w.low

variable [StackModel σ]

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
