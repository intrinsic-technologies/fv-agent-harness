import Kernel.Proofs.UserFaultCleanupPlan
import Kernel.Proofs.UserMapRunValues
import Kernel.Proofs.UserMapRunDelta

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserMap (translatePA translate_frame reset_translation value_iff
  value_bound translate_byte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c : PlatformState} {s i : Fin 16} {a : Addr}

namespace Cleaned
variable (h : Cleaned w e s i a b c)
include h

theorem translate (ha : ExitStack a) (t : Fin 16) (v : Addr) :
    translatePA c.cpu.external t v =
      if t = i then 0 else translatePA b.cpu.external t v := by
  split
  · subst t
    exact reset_translation h.installed v
  · exact (translate_frame v (h.peer ha ‹_›)).1

theorem value_at (ha : ExitStack a) (im : UserState.Image b.cpu.external)
    (path : Span e sig (CleanupStep w e sig) k b j c) (t : Fin 16) (v : Addr) (u : UInt8) :
    userMappedByte c.cpu.external v.toNat u t ↔
      t ≠ i ∧ userMappedByte b.cpu.external v.toNat u t := by
  rw [value_iff (h.machine.image.slots t),value_iff (im.slots t),h.translate ha]
  by_cases same : t = i
  · simp [same]
  rw [ite_eq_right same]
  have slot := CleanupStep.slotFrame path h.machine.ready.world t
  constructor
  · rintro ⟨nz,read⟩
    have inside := userByteAddress_in_slot (translate_byte (im.slots t) nz)
    exact ⟨same,nz,(slot _ inside).symm.trans read⟩
  · rintro ⟨_,nz,read⟩
    have inside := userByteAddress_in_slot (translate_byte (im.slots t) nz)
    exact ⟨nz,(slot _ inside).trans read⟩

theorem values (ha : ExitStack a) (im : UserState.Image b.cpu.external)
    (path : Span e sig (CleanupStep w e sig) k b j c) (t : Fin 16) (v : Nat) (u : UInt8) :
    userMappedByte c.cpu.external v u t ↔ t ≠ i ∧ userMappedByte b.cpu.external v u t := by
  by_cases low : v < 2^64
  · have eq : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt low]
    have result := h.value_at ha im path t (BitVec.ofNat 64 v) u
    rw [eq] at result
    exact result
  exact ⟨fun p => (low (value_bound p)).elim,fun p => (low (value_bound p.2)).elim⟩

end Cleaned
end Kernel.Proofs.Direct.SlotModel.FaultDispatch
