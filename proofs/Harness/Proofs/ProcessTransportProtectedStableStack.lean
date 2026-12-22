import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

theorem stablePush : StablePush := by
  intro zone σ mem bindings trans event model data sep s t j v cert call low target
  refine ⟨protectedPush cert call low target,?_⟩
  have addr : (pushAddr s).toNat = (stackPtr s).toNat - 8 :=
    BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)
  have fits : (pushAddr s).toNat + 8 ≤ 2^64 := by
    have := (stackPtr s).isLt
    omega
  exact .change call.step (Binary.store call.mem fits) (by omega)

section
variable [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s t : X86.State σ}
    {j n top : Nat} {x : Word} {v : BitVec n}

theorem PacketStore.stableNetwork (h : PacketStore s t j x v)
    (lo : 0x10002f280 ≤ x.toNat) (hi : x.toNat + n/8 ≤ 0x100060130)
    (target : ProtectedOffset j := by decide) :
    ProtectedWalk s t ∧ StableWalk 0x100060130 s t :=
  ⟨h.network lo hi target, .change h.next h.toPutBlock.change hi⟩

theorem PacketStore.stableBeforeTables (h : PacketStore s t j x v)
    (bounds : 0x10002e000 ≤ x.toNat ∧ x.toNat + n/8 ≤ 0x10002e030)
    (target : ProtectedOffset j := by decide) :
    ProtectedWalk s t ∧ StableWalk 0x100060130 s t :=
  ⟨h.beforeTables bounds target,
    .change h.next h.toPutBlock.change (Nat.le_trans bounds.2 (by decide))⟩

theorem PacketStore.stableStack (h : PacketStore s t j x v)
    (lo : Launch.Machine.srcEnd ≤ x.toNat) (hi : x.toNat + n/8 ≤ top)
    (target : ProtectedOffset j := by decide) :
    ProtectedWalk s t ∧ StableWalk top s t :=
  ⟨h.stack lo target, .change h.next h.toPutBlock.change hi⟩
end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
