import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.SysTransitionParkStores
import Kernel.Proofs.SysTransitionRequest
import Kernel.Proofs.NanoTimeReply
import Kernel.Proofs.NetRunFirst
import Kernel.Proofs.HighCopyWritePool
import Kernel.Proofs.SlotPhysTrack

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def PhysKeep (p : Addr) : Prop :=
  ParkKeep p ∨ GuardBytes p ∨ Window 0x20d1f4 4 p ∨ NanoTime.Sys.clockBytes p ∨
    Kernel.Proofs.Direct.NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p

variable {p : Addr}

theorem ParkKeep.phys (h : ParkKeep p) : PhysKeep p := .inl h

theorem PhysKeep.nat (hp : PhysKeep p) :
    (0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x20c3d8) ∨ (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x211d60) ∨
      (∃ q, q < 4 ∧ ((0x212960 + 4120 * q ≤ p.toNat ∧ p.toNat < 0x212960 + 4120 * q + 4) ∨
        (0x212960 + 4120 * q + 12 ≤ p.toNat ∧ p.toNat < 0x212960 + 4120 * q + 4120))) ∨
      (0x629968 ≤ p.toNat ∧ p.toNat < 0x629978) ∨ (0x62a988 ≤ p.toNat ∧ p.toNat < 0x62a9e2) := by
  rcases hp with h | h | h | h | h | h
  · rcases h.nat with h | h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega,h.2⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))
  · unfold GuardBytes at h
    rcases h with h | ⟨i,h⟩
    · unfold Window at h
      exact .inr (.inl ⟨by omega,by omega⟩)
    · have := i.isLt
      unfold Window at h
      exact .inr (.inl ⟨by omega,by omega⟩)
  · unfold Window at h
    exact .inr (.inl ⟨by omega,by omega⟩)
  · unfold NanoTime.Sys.clockBytes Window at h
    rcases h with h | h
    · exact .inr (.inl ⟨by omega,by omega⟩)
    · exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  · unfold Kernel.Proofs.Direct.NetRun.BudgetBytes Window at h
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))
  · unfold Window at h
    exact .inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))

theorem PhysKeep.bounds (hp : PhysKeep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h | h <;> omega

theorem PhysKeep.lt32 (hp : PhysKeep p) : p.toNat < 2^32 := by
  have := hp.bounds
  omega

theorem phys_kstack (p : Addr) (hp : PhysKeep p) : ¬ StackCopy.KStack p := by
  have := hp.bounds
  unfold StackCopy.KStack
  omega

theorem PhysKeep.not_high (lo : 0x62a9e2 ≤ p.toNat) : ¬ PhysKeep p := by
  intro hp
  have := hp.bounds
  omega

theorem PhysKeep.not_pool {w : InitialWorld} {v : UInt8} (h : HighCopy.PoolLog w p v) :
    ¬ PhysKeep p := by
  unfold HighCopy.PoolLog at h
  exact PhysKeep.not_high (by omega)

theorem PhysKeep.not_files (lo : 0x211d60 ≤ p.toNat) (hi : p.toNat < 0x212960) :
    ¬ PhysKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h | h <;> omega

theorem PhysKeep.not_pipe_body {q : Nat} (hq : q < 16) (boot : 4 ≤ q) (lo : 0x212960 + 4120 * q + 12 ≤ p.toNat)
    (hi : p.toNat < 0x212960 + 4120 * q + 4120) : ¬ PhysKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨r,_,h | h⟩ | h | h <;> omega

theorem PhysKeep.not_meta (lo : 0x222ae0 ≤ p.toNat) (hi : p.toNat < 0x629300) : ¬ PhysKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h | h <;> omega

theorem PhysKeep.not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) :
    ¬ PhysKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h | h <;> omega

theorem PhysKeep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ PhysKeep p :=
  PhysKeep.not_files (by omega) (by omega)

theorem PhysKeep.not_buf {i : Nat} (hi : i < 4096) : ¬ PhysKeep (PrepCopy.Pipe.buf + bump i) := by
  have h := PrepCopy.Pipe.buf_nat hi
  exact PhysKeep.not_buffer (by omega) (by omega)

theorem phys_frame_away {base : Addr} (lo : 0x1220000 ≤ base.toNat) (hi : base.toNat + 8 ≤ 0x1240000) :
    ∀ i, i < 8 → ¬ PhysKeep (base + BitVec.ofNat 64 i) := by
  intro i hi8 hp
  apply phys_kstack _ hp
  have e := addr_sum base i (by omega)
  unfold StackCopy.KStack
  omega

theorem PhysKeep.slot (hp : PhysKeep p) : StackCopy.PhysKeep p := by
  rcases hp with h | h | h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inl (.inr h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

end Kernel.Proofs.Direct.SlotModel.SysTransition
