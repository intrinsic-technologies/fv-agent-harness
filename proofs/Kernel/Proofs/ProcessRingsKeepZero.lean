import Kernel.Proofs.ProcessRingsKeepPhys
import Kernel.Proofs.SysTransitionPark
import Kernel.Proofs.ScheduleRunFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def PhysKeep0 (p : Addr) : Prop := PhysKeep p ∨ SavedFrame 0 p

variable {p : Addr}

theorem PhysKeep.phys0 (h : PhysKeep p) : PhysKeep0 p := .inl h
theorem ParkKeep.phys0 (h : ParkKeep p) : PhysKeep0 p := .inl (.inl h)
theorem NonRow.phys0 (h : NonRow PhysKeep p) : NonRow PhysKeep0 p :=
  ⟨h.1.phys0,h.2⟩
theorem SavedFrame.phys0 (h : SavedFrame 0 p) : PhysKeep0 p := .inr h

theorem PhysKeep0.nat (hp : PhysKeep0 p) :
    (0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x20c3d8) ∨ (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x211d60) ∨
      (∃ q, q < 4 ∧ ((0x212960 + 4120 * q ≤ p.toNat ∧ p.toNat < 0x212960 + 4120 * q + 4) ∨
        (0x212960 + 4120 * q + 12 ≤ p.toNat ∧ p.toNat < 0x212960 + 4120 * q + 4120))) ∨
      (0x629968 ≤ p.toNat ∧ p.toNat < 0x629978) ∨ (0x62a988 ≤ p.toNat ∧ p.toNat < 0x62a9e2) := by
  rcases hp with h | h
  · exact h.nat
  · have e : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
    unfold SavedFrame Window at h
    rw [e] at h
    exact .inr (.inl ⟨by omega,by omega⟩)

theorem PhysKeep0.bounds (hp : PhysKeep0 p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp.nat with h | h | ⟨q,_,h⟩ | h | h <;> omega

theorem phys0_kstack (p : Addr) (hp : PhysKeep0 p) : ¬ StackCopy.KStack p := by
  have := hp.bounds
  unfold StackCopy.KStack
  omega

theorem PhysKeep0.not_high (lo : 0x62a9e2 ≤ p.toNat) : ¬ PhysKeep0 p := by
  intro hp
  have := hp.bounds
  omega

theorem PhysKeep0.not_pool {w : InitialWorld} {v : UInt8} (h : HighCopy.PoolLog w p v) :
    ¬ PhysKeep0 p := by
  unfold HighCopy.PoolLog at h
  exact PhysKeep0.not_high (by omega)

theorem PhysKeep0.not_files (lo : 0x211d60 ≤ p.toNat) (hi : p.toNat < 0x212960) :
    ¬ PhysKeep0 p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h⟩ | h | h <;> omega

theorem PhysKeep0.not_pipe_body {q : Nat} (hq : q < 16) (boot : 4 ≤ q) (lo : 0x212960 + 4120 * q + 12 ≤ p.toNat)
    (hi : p.toNat < 0x212960 + 4120 * q + 4120) : ¬ PhysKeep0 p := by
  intro hp
  rcases hp.nat with h | h | ⟨r,_,h⟩ | h | h <;> omega

theorem PhysKeep0.not_meta (lo : 0x222ae0 ≤ p.toNat) (hi : p.toNat < 0x629300) : ¬ PhysKeep0 p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h⟩ | h | h <;> omega

theorem PhysKeep0.not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) :
    ¬ PhysKeep0 p := by
  intro hp
  rcases hp.nat with h | h | ⟨q,_,h⟩ | h | h <;> omega

theorem PhysKeep0.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ PhysKeep0 p :=
  PhysKeep0.not_files (by omega) (by omega)

theorem PhysKeep0.nonRow_head (q : Fin 16) {k : Nat} (hk : k < 8) :
    ¬ NonRow PhysKeep0 (PrepCopy.Pipe.headAddr q + BitVec.ofNat 64 k) := by
  rintro ⟨h | h,ne⟩
  · exact PhysKeep.nonRow_head q hk ⟨h,ne⟩
  have eq : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
  have head := PrepCopy.Pipe.head_nat q
  have addr := addr_sum (PrepCopy.Pipe.headAddr q) k (by omega)
  unfold SavedFrame Window at h
  omega

theorem PhysKeep0.nonRow_count (q : Fin 16) {k : Nat} (hk : k < 4) :
    ¬ NonRow PhysKeep0 (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) := by
  rintro ⟨h | h,ne⟩
  · exact PhysKeep.nonRow_count q hk ⟨h,ne⟩
  have eq : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
  have count := PrepCopy.Pipe.count_nat q
  have addr := addr_sum (PrepCopy.Pipe.countAddr q) k (by omega)
  unfold SavedFrame Window at h
  omega

theorem PhysKeep0.nonRow_ring (q : Fin 16) (v : BitVec 32) (i : Nat) :
    ¬ NonRow PhysKeep0 (PrepCopy.Pipe.ring q v i) := by
  rintro ⟨h | h,ne⟩
  · exact PhysKeep.nonRow_ring q v i ⟨h,ne⟩
  have eq : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
  have ring := PrepCopy.Pipe.ring_nat q v i
  have data := PrepCopy.Pipe.data_nat q
  unfold SavedFrame Window at h
  omega

theorem PhysKeep0.not_buf {i : Nat} (hi : i < 4096) : ¬ PhysKeep0 (PrepCopy.Pipe.buf + bump i) := by
  have h := PrepCopy.Pipe.buf_nat hi
  exact PhysKeep0.not_buffer (by omega) (by omega)

theorem phys0_frame_away {base : Addr} (lo : 0x1220000 ≤ base.toNat) (hi : base.toNat + 8 ≤ 0x1240000) :
    ∀ i, i < 8 → ¬ PhysKeep0 (base + BitVec.ofNat 64 i) := by
  intro i hi8 hp
  apply phys0_kstack _ hp
  have e := addr_sum base i (by omega)
  unfold StackCopy.KStack
  omega

theorem PhysKeep0.nmi (hp : PhysKeep0 p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
