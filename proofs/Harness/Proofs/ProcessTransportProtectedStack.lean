import Harness.Proofs.ProcessTransportProtectedLibSpec
import Harness.Proofs.ProcessScrubWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

private theorem ordinaryTarget {σ : Type} [PhysicalMemory σ] {t : X86.State σ} {j : Nat}
    (ip : t.RIP = pcAt j) (target : ProtectedOffset j) : ProtectedTarget t := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨target.1,target.2.1,fun eq => (target.2.2 eq).elim⟩

theorem protectedPush : ProtectedPush := by
  intro zone σ mem bindings trans event model data sep s t j v cert call low target
  have addr : (pushAddr s).toNat = (stackPtr s).toNat - 8 :=
    BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)
  have fits : (pushAddr s).toNat + 8 ≤ 2^64 := by
    have := (stackPtr s).isLt
    omega
  have ch := Binary.store call.mem fits
  exact .one cert (.stack ch (by omega)) (ordinaryTarget call.rip target)

section
variable [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ} {j n : Nat} {x : Word} {v : BitVec n}

private theorem packetBelow (h : PacketStore s t j x v)
    (safe : (0x10002e000 ≤ x.toNat ∧ x.toNat + n/8 ≤ 0x10002e030) ∨
      (0x10002f280 ≤ x.toNat ∧ x.toNat + n/8 ≤ 0x100060130))
    (target : ProtectedOffset j) : ProtectedWalk s t := by
  have ch := h.toPutBlock.change
  refine .one h.cert ⟨Code.preserve ch (.inl ?_) (.inl ?_), .outside ch ?_⟩
    (ordinaryTarget h.rip target)
  · change x.toNat + n/8 ≤ 0x100de79a4
    omega
  · change x.toNat + n/8 ≤ 0x103ef0000
    omega
  · rcases safe with early | net
    · exact .inl (.inr early)
    · exact .inr (.inl net)

theorem PacketStore.network (h : PacketStore s t j x v)
    (lo : 0x10002f280 ≤ x.toNat) (hi : x.toNat + n/8 ≤ 0x100060130)
    (target : ProtectedOffset j := by decide) : ProtectedWalk s t :=
  packetBelow h (.inr ⟨lo,hi⟩) target

theorem PacketStore.beforeTables (h : PacketStore s t j x v)
    (bounds : 0x10002e000 ≤ x.toNat ∧ x.toNat + n/8 ≤ 0x10002e030)
    (target : ProtectedOffset j := by decide) : ProtectedWalk s t :=
  packetBelow h (.inl bounds) target

theorem PacketStore.stack (h : PacketStore s t j x v)
    (lo : Launch.Machine.srcEnd ≤ x.toNat)
    (target : ProtectedOffset j := by decide) : ProtectedWalk s t :=
  .one h.cert (.stack h.toPutBlock.change lo) (ordinaryTarget h.rip target)
end

theorem protectedPacketStores : ProtectedPacketStores where
  network := by
    intro zone σ mem bindings trans event model data sep s t j n x v h lo hi target
    exact h.network lo hi target
  beforeTables := by
    intro zone σ mem bindings trans event model data sep s t j n x v h bounds target
    exact h.beforeTables bounds target
  stack := by
    intro zone σ mem bindings trans event model data sep s t j n x v h lo target
    exact h.stack lo target

end JobChannel.HTTPS.Agent.ServiceElf.Transport
