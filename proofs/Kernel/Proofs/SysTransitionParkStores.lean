import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.PrepCopyPipeArea

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {p : Addr}

theorem ParkKeep.nat (hp : ParkKeep p) :
    (0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x20c3d8) ∨ (0x20d210 ≤ p.toNat ∧ p.toNat < 0x211d60) ∨
      (∃ q, q < 4 ∧ ((0x212960 + 4120 * q ≤ p.toNat ∧ p.toNat < 0x212960 + 4120 * q + 4) ∨
        (0x212960 + 4120 * q + 12 ≤ p.toNat ∧ p.toNat < 0x212960 + 4120 * q + 4120))) ∨
      (0x62a9c6 ≤ p.toNat ∧ p.toNat < 0x62a9dc) := by
  rcases hp with ⟨j,rfl⟩ | hw | hw | ⟨i,hw⟩ | ⟨q,hw⟩
  · have := j.isLt
    rw [filter_nat]
    exact .inl ⟨by omega,by omega⟩
  · unfold Window at hw
    exact .inr (.inr (.inr ⟨by omega,by omega⟩))
  · unfold Window at hw
    exact .inr (.inr (.inr ⟨by omega,by omega⟩))
  · have := i.isLt
    unfold Window at hw
    exact .inr (.inl ⟨by omega,by omega⟩)
  · rcases hw with hw | hw
    · unfold Window at hw
      rw [pipe_nat] at hw
      exact .inr (.inr (.inl ⟨q.val,q.isLt,.inl hw⟩))
    · unfold BootRow Window at hw
      exact .inr (.inr (.inl ⟨q.val,q.isLt,.inr ⟨by omega,by omega⟩⟩))

theorem ParkKeep.not_files (lo : 0x211d60 ≤ p.toNat) (hi : p.toNat < 0x212960) :
    ¬ ParkKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h <;> omega

theorem ParkKeep.not_pipe_body {q : Nat} (hq : q < 16) (boot : 4 ≤ q) (lo : 0x212960 + 4120 * q + 12 ≤ p.toNat)
    (hi : p.toNat < 0x212960 + 4120 * q + 4120) : ¬ ParkKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨r,_,h | h⟩ | h <;> omega

theorem ParkKeep.not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) :
    ¬ ParkKeep p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h <;> omega

theorem ParkKeep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ ParkKeep p :=
  ParkKeep.not_files (by omega) (by omega)

theorem ParkKeep.not_buf {i : Nat} (hi : i < 4096) : ¬ ParkKeep (PrepCopy.Pipe.buf + bump i) := by
  have h := PrepCopy.Pipe.buf_nat hi
  exact ParkKeep.not_buffer (by omega) (by omega)

end Kernel.Proofs.Direct.SlotModel.SysTransition
