import Kernel.Proofs.FlowCertPath
import Kernel.Proofs.FlowCertAdminTails

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def dword (dst : Addr) (i : Nat) : Addr := dst + BitVec.ofNat 64 (4*i)
def offWords (dst : Addr) (first limit : Nat) (p : Addr) :=
  ¬ Window (dst.toNat + 4*first) (4*(limit-first)) p

structure Dwords (dst : Addr) (first limit : Nat) (f : Nat → BitVec 32)
    (m : Ram) (i : Nat) (r : Ram) : Prop where
  lower : first ≤ i
  written : ∀ j, first ≤ j → j < i → BusMemory.ValueAt r (dword dst j) (f j)
  frame : Frame (offWords dst first limit) m r

variable {m r : Ram} {src dst : Addr} {first limit i : Nat} {f : Nat → BitVec 32}

theorem scaled4 (i : Nat) : bump i <<< 2 = BitVec.ofNat 64 (4*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i * BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]

theorem Dwords.start : Dwords dst first limit f m first m :=
  ⟨Nat.le_refl _,fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim,Frame.refl _⟩

theorem Dwords.store (h : Dwords dst first limit f m i r) (hi : i < limit)
    (inside : Inside Dma dst (4*limit)) :
    Dwords dst first limit f m (i+1) (memStore r (dword dst i) (f i)) := by
  have low := inside.1
  have fst := h.lower
  have here : (dword dst i).toNat = dst.toNat + 4*i := addr_sum _ _ (by omega)
  refine ⟨by omega,?_,?_⟩
  · intro j lo lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|old
    · exact memStore_getElem?_self_of_le _ _ _ (by decide)
    · have there : (dword dst j).toNat = dst.toNat + 4*j := addr_sum _ _ (by omega)
      refine (h.written j lo old).frame
        (Frame.afterWrite r (dword dst i) (f i) (P := fun p => p.toNat < (dword dst i).toNat)
          (Frame.refl _) (by omega) fun _ hp l _ => Nat.not_lt_of_ge l hp) ?_
      intro k hk
      rw [addr_sum _ _ (by omega)]
      omega
  · exact Frame.afterWrite r (dword dst i) (f i) h.frame (by omega)
      fun p hp lo up => hp (by unfold Window; omega)

theorem Dwords.source (h : Dwords dst first limit f m i r)
    (inside : Inside Dma dst (4*limit)) : Frame Workspace m r := by
  apply h.frame.mono
  intro p hp hit
  have hl := h.lower
  unfold Window at hit
  have pos : first < limit := by omega
  have dma := (inside.2.2 p (by omega) (by omega)).bounds
  unfold Workspace at hp
  omega

theorem queueInside : Inside Dma 0x1609000 512 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x1609000 ≤ p.toNat at lo
  change p.toNat < 0x1609200 at hi
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

theorem adminInside (head : Nat) : Inside Dma (Tx.adminSqEntryAddr head) 64 := by
  change Inside Dma (BitVec.ofNat 64 (0x1601000 + 64*(head%32))) 64
  unfold Inside
  rw [addr_nat (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

end Kernel.Proofs.Direct.FlowCert
