import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.UserCopyRunLowPolicy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp switchRetry current)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem slotNic (hw : valid w) {i : Fin 16} {p : Addr} {v : UInt8}
    (hit : UserCopy.Bulk.slotStores true i p v) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hit.2.1
  unfold NicMemory
  rw [nic_addr hw]
  rintro (h | h)
  · change (0x01600000#64).toNat ≤ p.toNat ∧ p.toNat < (0x01600000#64).toNat + 0x00400000 at h
    simp only [BitVec.reduceToNat] at h
    omega
  · change (0xa8000000#64).toNat ≤ p.toNat ∧ p.toNat < (0xa8000000#64).toNat + enaBarSize at h
    simp only [BitVec.reduceToNat,enaBarSize] at h
    omega

theorem serviceRoot (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (zero : roundSlot first n = 0) :
    ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0 := by
  intro v act
  rw [h.facts.cr3,Kernel.Proofs.Direct.Schedule.active_root] at act
  by_cases sw : flag = true
  · simp only [sw,↓reduceIte] at act
    exact (Option.some.inj act).symm
  simp only [sw,Bool.false_eq_true,↓reduceIte] at act
  have cur : current x.cpu.external = 0 := by
    apply Decidable.of_not_not
    intro nz
    exact sw (h.entry.switched.symm.trans (Schedule.switchRetry.eq.mpr ⟨zero,nz⟩))
  have eq := h.entry.facts.root.cur.symm.trans cur
  rw [act] at eq
  exact (by decide +kernel : ∀ j : Fin 16, slotWord (some j) = 0 → j = 0) v eq

end Kernel.Proofs.Direct.SlotModel.SysTransition
