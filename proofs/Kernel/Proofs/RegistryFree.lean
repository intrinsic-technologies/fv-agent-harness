import Kernel.Proofs.RegistryLoader
import Kernel.Proofs.RoleLoaderStatic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees
open Direct Direct.RoleLoader
set_option autoImplicit false

def freeBytes (p : Addr) : Prop :=
  ∃ i : Fin 16, 3 ≤ i.val ∧ Window ((proc i).toNat + 688) 20 p

def FreeSlots (m : Ram) : Prop :=
  ∀ p, freeBytes p → peek m p = some 0

variable {m n : Ram} {i : Fin 16} {p : Addr} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b : PlatformState} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem free_bounds (hp : freeBytes p) :
    0x20d210 + 912 * 3 ≤ p.toNat ∧ p.toNat < 0x210b10 := by
  obtain ⟨j,_,h⟩ := hp
  unfold Window at h
  rw [proc_nat] at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem identity_roles (h : IdentityRange i p) : roleBytes p := by
  unfold IdentityRange at h
  rw [proc_nat] at h
  exact ⟨i,h⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem free_roles (hp : freeBytes p) : roleBytes p := by
  obtain ⟨j,_,h⟩ := hp
  apply identity_roles (i := j)
  unfold Window at h
  unfold IdentityRange Window
  omega

theorem free_at_paging (hb : Booted pin w e b) (h : Paging.Exit w e sig b k) :
    FreeSlots (traceWith e sig b k).cpu.external := by
  intro p hp
  have bounds := free_bounds hp
  have bss : inBSS p := by unfold inBSS; omega
  exact (h.2.2.2.data p ⟨.inr bss, by unfold Window; omega⟩).trans (boot_bss hb p bss)

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.frame (h : FreeSlots m) (f : Frame freeBytes m n) : FreeSlots n :=
  fun p hp => (f p hp).trans (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.of_roles (h : FreeSlots m) (f : Frame roleBytes m n) : FreeSlots n :=
  h.frame (f.mono fun _ => free_roles)

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.value (h : FreeSlots m) (i : Fin 16) (hi : 3 ≤ i.val) :
    BusMemory.ValueAt m (proc i + BitVec.ofNat 64 688) 0#32 := by
  have area : Inside freeBytes (proc i + BitVec.ofNat 64 688) 4 := by
    have := proc_nat i
    unfold Inside
    rw [addr_sum _ _ (by omega)]
    exact ⟨by omega,by omega,fun _ lo up => ⟨i,hi,lo,by omega⟩⟩
  intro j hj
  rw [h _ (area.byte j hj)]
  simp [storedByte]

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.state (h : FreeSlots m) (i : Fin 16) (hi : 3 ≤ i.val) :
    field m i 688 = 0 := by
  apply UInt32.toBitVec_inj.mp
  rw [field_read m i (by decide)]
  exact (h.value i hi).ram rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.capValue (h : FreeSlots m) (i : Fin 16) (hi : 3 ≤ i.val) :
    BusMemory.ValueAt m (proc i + BitVec.ofNat 64 704) 0#32 := by
  have area : Inside freeBytes (proc i + BitVec.ofNat 64 704) 4 := by
    have := proc_nat i
    unfold Inside
    rw [addr_sum _ _ (by omega)]
    exact ⟨by omega,by omega,fun _ lo up => ⟨i,hi,by omega,by omega⟩⟩
  intro j hj
  rw [h _ (area.byte j hj)]
  simp [storedByte]

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.net (h : FreeSlots m) (i : Fin 16) (hi : 3 ≤ i.val) :
    field m i 704 = 0 := by
  apply UInt32.toBitVec_inj.mp
  rw [field_read m i (by decide)]
  exact (h.capValue i hi).ram rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_lt_three (r : Role) : r.slot.val < 3 := by cases r <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.clear (h : FreeSlots m) (r : Role)
    (f : Frame (fun p => freeBytes p ∧ ¬ Window (proc r.slot).toNat 912 p) m n) :
    FreeSlots n := by
  apply h.frame
  apply f.mono
  intro p hp
  have := slot_lt_three r
  have low := (free_bounds hp).1
  refine ⟨hp,?_⟩
  unfold Window
  rw [proc_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeSlots.setFields (h : FreeSlots m) (r : Role) (uid net fs fork : BitVec 32) :
    FreeSlots (RoleLoader.setFields m r.slot uid net fs fork) := by
  apply h.frame
  apply (setFields_frame m r.slot uid net fs fork).mono
  intro p hp
  have := slot_lt_three r
  have low := (free_bounds hp).1
  unfold outsideFields Window
  rw [proc_nat]
  omega

end Kernel.Proofs.Registry
