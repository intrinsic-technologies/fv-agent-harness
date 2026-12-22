import Kernel.Proofs.ProcessOutScheduleReadSpec
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

def Keep (p : Addr) : Prop := PhysKeep0 p ∨ Fields p

variable {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldsRange (h : Fields p) :
    (0x20d000 ≤ p.toNat ∧ p.toNat < 0x212960) ∨
      (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x629300) := by
  rcases h with (small | metadata) | ⟨i,fd⟩ | ⟨j,file⟩
  · unfold Window at small
    omega
  · exact .inr metadata
  · unfold Window at fd
    omega
  unfold Window at file
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bounds (hp : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with hp | hp
  · exact hp.bounds
  have := fieldsRange hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem notOffset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ Keep p := by
  rintro (old | (small | metadata) | ⟨i,fd⟩ | ⟨r,file⟩)
  · exact PhysKeep0.not_offset hj hk at_ old
  · unfold Window at small
    omega
  · omega
  · unfold Window at fd
    omega
  unfold Window at file
  by_cases eq : r.val = j <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem notPipe {q : Nat} (hq : q < 16) (boot : 4 ≤ q)
    (lo : 0x212960 + 4120 * q + 12 ≤ p.toNat)
    (hi : p.toNat < 0x212960 + 4120 * q + 4120) : ¬ Keep p := by
  rintro (old | new)
  · exact PhysKeep0.not_pipe_body hq boot lo hi old
  have := fieldsRange new
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem notBuffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Keep p := by
  rintro (old | new)
  · exact PhysKeep0.not_buffer lo hi old
  have := fieldsRange new
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem journalKeep : ReadKeep Keep where
  park _ hp := .inl hp.phys0
  stack _ hp := by
    have := bounds hp
    unfold SlotModel.StackCopy.KStack
    omega
  nmi _ hp := by
    have := bounds hp
    rw [InterruptFrame.inside]
    omega
  avoid q := by
    refine ⟨?_,?_,?_⟩
    · intro _ hp
      have := bounds hp.1
      rw [InterruptFrame.inside]
      omega
    · rintro k hk ⟨old | fields,ne⟩
      · exact (ReadKeep.phys0.avoid q).head k hk ⟨old,ne⟩
      have head := PrepCopy.Pipe.head_nat q
      have addr := addr_sum (PrepCopy.Pipe.headAddr q) k (by omega)
      have := fieldsRange fields
      omega
    rintro k hk ⟨old | fields,ne⟩
    · exact (ReadKeep.phys0.avoid q).count k hk ⟨old,ne⟩
    have count := PrepCopy.Pipe.count_nat q
    have addr := addr_sum (PrepCopy.Pipe.countAddr q) k (by omega)
    have := fieldsRange fields
    omega

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.ProcessOutScheduleReads [
  Kernel.Proofs.Direct.SlotModel.SysTransition.ReadKeep.phys0 => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read.journalKeep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0 => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0.bounds => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0.not_offset => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read.notOffset,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0.not_pipe_body => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read.notPipe,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0.not_buffer => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read.notBuffer
] in Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanXKS0
  Kernel.Proofs.Direct.SlotModel.VectorIO.readvTrapPlanS0
