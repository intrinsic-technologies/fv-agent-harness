import Kernel.Proofs.UserInstrFetch

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {i : Fin 16} {p : Addr} {m n : Ram} {w : InitialWorld}

private theorem slotLow {j : Fin 16} (h : (c6iMetalLayout.slotRange j).contains p) :
    47 * 2^30 ≤ p.toNat :=
  Nat.le_trans (c6iMetalLayout_slotBounds j).1 h.1

private theorem slotExclusion {j : Fin 16} (ne : j ≠ i)
    (h : (c6iMetalLayout.slotRange i).contains p) : ¬ (c6iMetalLayout.slotRange j).contains p := by
  intro other
  have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint j i ne
  change (c6iMetalLayout.slotRange i).contains p at h
  change (c6iMetalLayout.slotRange j).contains p at other
  unfold PhysRange.contains at h other
  unfold PhysRange.disjoint at dis
  omega

private theorem remainingBounds (h : OtherSlotsPageTables Kernel.Spec.PinnedKernel.pinnedKernel i p) :
    0x1a00000 ≤ p.toNat ∧ p.toNat < 0x2090000 := by
  obtain ⟨j,_,mem⟩ := h
  have hd := c6iMetalLayout_slotTables.2.2.2.2.1 j
  change 0x1a00000 ≤ (c6iMetalLayout.slotPml4 j).toNat ∧
    (c6iMetalLayout.slotPml4 j).toNat + slotPtStride ≤ 0x2090000 at hd
  change (c6iMetalLayout.slotPml4 j).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotPml4 j).toNat + slotPtStride at mem
  omega

theorem ReadSet.notHidden (hp : ReadSet i p) : ¬ Hidden i p := by
  have ranges : (47 * 2^30 ≤ p.toNat) ∨
      (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000) ∨
      (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069) := by
    rcases hp with hs | ⟨ht,_⟩ | hd
    · exact .inl (slotLow hs)
    · exact .inr (.inl ht)
    · exact .inr (.inr hd)
  rintro ((hidden | other) | dma | bar | uart)
  · rcases hidden with code | ⟨boot,nd⟩ | pool | ⟨j,ne,hj⟩
    · have : p.toNat < 0x1200000 := code.2
      omega
    · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000 at boot
      apply nd
      change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069
      omega
    · change 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 at pool
      omega
    · have low := slotLow hj
      rcases hp with hs | ⟨ht,_⟩ | hd
      · exact slotExclusion ne hs hj
      · have : p.toNat < 0x21a00000 := ht.2
        omega
      · have : p.toNat < 0x1204069 := hd.2
        omega
  · have := remainingBounds other
    rcases hp with hs | ⟨_,no⟩ | hd
    · have := slotLow hs
      omega
    · exact no other
    · have : p.toNat < 0x1204069 := hd.2
      omega
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    omega
  · omega
  · change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at uart
    omega

theorem ReadSet.declared (hp : ReadSet i p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  rcases hp with slot | ⟨pt,_⟩ | d
  · exact .inr (.inr (.inr (.inr (.inl ⟨i,slot⟩))))
  · exact .inr (.inr (.inl pt))
  · refine .inr (.inl ?_)
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at d
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega

theorem Visible.agree (h : Visible i m n) : AgreeOn (ReadSet i) n m :=
  fun p hp => h.2 p hp.notHidden

theorem readSet_of_declared (eq : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) n m) :
    AgreeOn (ReadSet i) n m :=
  fun p hp => eq p hp.declared

structure ReplayWith (es : List (String × String)) (t u : BusCpu) (original other : Ram) : Prop where
  trace : u.traceEventsRev = t.traceEventsRev ++ es
  cpu : { t with external := u.external, traceEventsRev := u.traceEventsRev } = u
  uart : t.external.writesRev = u.external.writesRev
  stores : t.external.storesRev = u.external.storesRev
  bytes : ∀ p, peek original p = peek other p → peek t.external.ram p = peek u.external.ram p

variable {s t u : BusCpu} {es : List (String × String)}

theorem ReplayWith.nil (h : ReplayWith [] t u m n) : Replay t u m n := by
  refine ⟨?_,h.uart,h.stores,h.bytes⟩
  have hc := h.cpu
  rw [h.trace,List.append_nil] at hc
  exact hc

theorem ReplayWith.agree (rep : ReplayWith es t u m n) {P : Addr → Prop}
    (eq : AgreeOn P n m) : AgreeOn P u.external.ram t.external.ram :=
  fun p hp => (rep.bytes p (eq p hp).symm).symm

def StackSupport (m n : Ram) : Prop :=
  ∀ p, TrapFrameBytes c6iMetalLayout p → (peek m p).isSome → (peek n p).isSome

theorem Visible.stack (h : Visible i m n) : StackSupport m n :=
  fun p _ => (h.1 p).mpr

theorem stack_of_declared (h : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) n m) :
    StackSupport m n := by
  intro p hp
  have boot : c6iMetalLayout.bootTables.contains p := by
    change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x123ffd0+48) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x121ffd0+48) at hp
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega
  rw [show peek n p = peek m p from h p (.inr (.inl boot))]
  exact id

variable [Bindings]

end Kernel.Proofs.Direct.UserInstr
