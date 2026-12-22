import Kernel.Proofs.RegistryFree

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees
open Direct Direct.RoleLoader FieldRegions SymbolRegions
set_option autoImplicit false

def loadingBytes (p : Addr) : Prop :=
  roleBytes p ∨ fileBytes p ∨ Window 0x20d1f4 4 p

structure Loading (count : Nat) (m : Ram) : Prop where
  files : EmptyFiles m
  free : FreeSlots m
  fields : ∀ i : Fin 16, i.val < count → Fields m i
  next : memLoad m 0x20d1f4 32 = BitVec.ofNat 32 (count+1)

variable {m n : Ram} {i : Fin 16} {p : Addr} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b : PlatformState} {k count : Nat}

theorem pid_inside : Inside (Window 0x20d1f4 4) 0x20d1f4 4 :=
  ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

theorem loading_bounds (hp : loadingBytes p) :
    0x20d1f4 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
  rcases hp with ⟨i,h⟩ | hp | h
  · unfold Window at h
    omega
  · have := file_bounds hp
    omega
  · unfold Window at h
    omega

theorem Loading.frame (h : Loading count m) (f : Frame loadingBytes m n) :
    Loading count n :=
  ⟨h.files.of_frame f (fun _ hp => .inr (.inl hp)),
   h.free.of_roles (f.mono (fun _ => Or.inl)),
   fun i hi => (h.fields i hi).frame (f.mono fun _ hp => .inl (identity_roles hp)),
   (f.load (n := 32) (pid_inside.mono (fun _ hp => .inr (.inr hp)))).trans h.next⟩

theorem Loading.advance (r : Role) (h : Loading r.slot.val m)
    (zero : Direct.Bytes n (proc r.slot).toNat 912 (fun _ => 0))
    (f : Frame (fun p => loadingBytes p ∧ ¬ Window (proc r.slot).toNat 912 p) m n) :
    Loading (r.slot.val+1) (setFields n r.slot (BitVec.ofNat 32 (r.slot.val + 1))
      (if r.slot.val = 0 then 1 else 0) (if r.slot.val = 1 then 1 else 0)
      (if r.slot.val = 1 then 1 else 0)) := by
  have pid : Frame (Window 0x20d1f4 4) m n := by
    refine f.mono fun p hp => ⟨.inr (.inr hp),?_⟩
    unfold Window at hp ⊢
    rw [proc_nat]
    omega
  have next := (pid.load (n := 32) pid_inside).trans h.next
  have free := h.free.clear r (f.mono fun _ hp => ⟨.inl (free_roles hp.1),hp.2⟩)
  obtain ⟨files,here,next'⟩ := init_fields r h.files zero
    (f.mono fun _ hp => ⟨.inr (.inl hp.1),hp.2⟩) next
  refine ⟨files,free.setFields r _ _ _ _,?_,next'⟩
  intro i hi
  by_cases eq : i = r.slot
  · subst i
    exact here
  · have lt : i.val < r.slot.val := by
      have diff : i.val ≠ r.slot.val := fun same => eq (Fin.ext same)
      omega
    refine other_fields ?_ eq _ _ _ _
    apply (h.fields i lt).frame
    refine f.mono fun p hp => ⟨.inl (identity_roles hp),?_⟩
    unfold IdentityRange Window at hp
    rw [proc_nat] at hp
    unfold Window
    rw [proc_nat]
    omega

end Kernel.Proofs.Registry
