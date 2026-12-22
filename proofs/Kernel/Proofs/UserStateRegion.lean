import Kernel.Proofs.UserStateTree
import Kernel.Spec.Guarantees.AwsInterruptProfile

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Guarantees.Definitions

def PageReads (s : Fin 16) (p : Addr) : Prop :=
  BootPT.area p ∧ ∀ t, t ≠ s → ¬ (c6iMetalLayout.slotTables t).contains p

def Reads (s : Fin 16) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange s).contains p ∨ PageReads s p ∨ (DescriptorTables c6iMetalLayout).contains p

def Writes (s : Fin 16) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange s).contains p ∨ TrapFrameBytes c6iMetalLayout p ∨ NmiFrameBytes awsInterruptProfile p

variable {s : Fin 16} {p : Addr} {m n : Ram} {w : InitialWorld}

theorem slot_high (hp : (c6iMetalLayout.slotRange s).contains p) :
    47 * 2^30 ≤ p.toNat ∧ p.toNat < 2^38 :=
  ⟨Nat.le_trans (c6iMetalLayout_slotBounds s).1 hp.1,
    Nat.lt_of_lt_of_le hp.2 (c6iMetalLayout_slotBounds s).2.1⟩

theorem slot_tables (hp : (c6iMetalLayout.slotTables s).contains p) :
    0x1c10000 ≤ p.toNat ∧ p.toNat < 0x2090000 :=
  ⟨Nat.le_trans (BootPT.slot_bounds s).1 hp.1,Nat.lt_of_lt_of_le hp.2 (BootPT.slot_bounds s).2⟩

theorem PageReads.shared (s : Fin 16) (hp : BootPT.used p) : PageReads s p :=
  ⟨hp.area,fun t _ ht => (BootPT.slot_disjoint t ht).1 hp⟩

theorem PageReads.mmio (s : Fin 16) (hp : BootPT.ucUsed p) : PageReads s p :=
  ⟨hp.area,fun t _ ht => (BootPT.slot_disjoint t ht).2 hp⟩

theorem PageReads.slot (hp : (c6iMetalLayout.slotTables s).contains p) : PageReads s p := by
  have bound := slot_tables hp
  refine ⟨by unfold BootPT.area; omega,?_⟩
  intro t ne ht
  have d := c6iMetalLayout_slotTables.2.2.2.2.2 t s ne
  unfold PhysRange.disjoint at d
  unfold PhysRange.contains at hp ht
  omega

theorem Reads.bounds (h : Reads s p) :
    (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069) ∨
      (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000) ∨
      (47 * 2^30 ≤ p.toNat ∧ p.toNat < 2^38) := by
  rcases h with h | h | h
  · exact .inr (.inr (slot_high h))
  · exact .inr (.inl h.1)
  · exact .inl h

theorem Reads.visible (h : Reads s p) : ¬ HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel s p := by
  have bounds := h.bounds
  rintro ((code | stack | pool | ⟨t,ne,ht⟩) | ⟨t,ne,ht⟩)
  · change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000 at code
    omega
  · change (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000) ∧
      ¬ (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069) at stack
    omega
  · change 2^32 ≤ p.toNat ∧ p.toNat < 47 * 2^30 at pool
    omega
  · change (c6iMetalLayout.slotRange t).contains p at ht
    have high := slot_high ht
    rcases h with hs | page | desc
    · have d := c6iMetalLayout_valid.slotsPairwiseDisjoint t s ne
      unfold PhysRange.disjoint at d
      unfold PhysRange.contains at ht hs
      omega
    · have := page.1.2
      omega
    · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at desc
      omega
  · change (c6iMetalLayout.slotTables t).contains p at ht
    have size := slot_tables ht
    rcases h with hs | page | desc
    · have := slot_high hs
      omega
    · exact page.2 t ne ht
    · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at desc
      omega

theorem Reads.off_nic (h : Reads s p) (hw : valid w) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have := h.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem Reads.off_uart (h : Reads s p) : p ≠ statusPort := by
  have := h.bounds
  intro eq
  rw [eq,show statusPort.toNat = 0xea600005 by rfl] at this
  omega

theorem Writes.bounds (hp : Writes s p) :
    (47 * 2^30 ≤ p.toNat ∧ p.toNat < 2^38) ∨ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1240000) := by
  rcases hp with hs | ht | hn
  · exact .inl (slot_high hs)
  · change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at ht
    omega
  · change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at hn
    omega

theorem Protected.off_write (hp : Protected p) (s : Fin 16) : ¬ Writes s p := by
  intro hw
  have := hw.bounds
  unfold Protected BootPT.area Descriptors.Area at hp
  omega

theorem Protected.off_nic (hp : Protected p) (hw : valid w) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold Protected BootPT.area Descriptors.Area at hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

end Kernel.Proofs.Direct.UserState
