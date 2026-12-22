import Kernel.Proofs.RegistryEmpty
import Kernel.Proofs.RoleLoaderFields

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.RoleLoader
set_option autoImplicit false

variable {m n : Ram} {i j : Fin 16} {p : Addr}

def outsideFields (i : Fin 16) (p : Addr) : Prop :=
  ¬ Window 0x20d1f4 4 p ∧ ¬ Window (proc i).toNat 776 p

theorem outsideFields.file (i : Fin 16) (h : fileBytes p) : outsideFields i p := by
  unfold outsideFields
  rw [proc_nat]
  have low := (file_bounds h).1
  refine ⟨by unfold Window; omega,?_⟩
  rcases h with ⟨j,hj⟩ | h
  · unfold Window at hj ⊢
    by_cases lt : j.val < i.val <;> omega
  · unfold Window
    omega

theorem outsideFields.other (ne : j ≠ i) (h : IdentityRange j p) : outsideFields i p := by
  have diff : j.val ≠ i.val := fun eq => ne (Fin.ext eq)
  unfold IdentityRange Window at h
  rw [proc_nat] at h
  unfold outsideFields Window
  rw [proc_nat]
  by_cases lt : j.val < i.val <;> omega

theorem setFields_frame (m : Ram) (i : Fin 16) (uid net fs fork : BitVec 32) :
    Frame (outsideFields i) m (setFields m i uid net fs fork) := by
  have core {t : Ram} (off : Nat) (fit : off + 4 ≤ 776) (v : BitVec 32)
      (prev : Frame (outsideFields i) m t) :
      Frame (outsideFields i) m (memStore t (proc i + BitVec.ofNat 64 off) v) := by
    have base := proc_nat i
    have addr := addr_sum (proc i) off (by omega)
    refine Frame.afterWrite _ _ _ prev (by omega) ?_
    intro p hp lo hi
    exact hp.2 ⟨by omega,by omega⟩
  simp only [setFields]
  refine core 712 (by decide) _ ?_
  refine core 708 (by decide) _ ?_
  refine core 704 (by decide) _ ?_
  refine core 700 (by decide) _ ?_
  refine core 692 (by decide) _ ?_
  refine Frame.afterWrite _ _ _ ?_ (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)
  exact core 688 (by decide) _ (Frame.refl m)

theorem EmptyFiles.setFields (h : EmptyFiles m) (i : Fin 16) (uid net fs fork : BitVec 32) :
    EmptyFiles (RoleLoader.setFields m i uid net fs fork) :=
  h.of_frame (setFields_frame m i uid net fs fork) (fun _ => outsideFields.file i)

theorem other_fields (h : Fields m j) (ne : j ≠ i) (uid net fs fork : BitVec 32) :
    Fields (setFields m i uid net fs fork) j :=
  h.frame ((setFields_frame m i uid net fs fork).mono (fun _ => outsideFields.other ne))

theorem init_fields (r : Role) (empty : EmptyFiles m)
    (zero : Direct.Bytes n (proc r.slot).toNat 912 (fun _ => 0))
    (f : Frame (fun p => fileBytes p ∧ ¬ Window (proc r.slot).toNat 912 p) m n)
    (next : memLoad n 0x20d1f4 32 = BitVec.ofNat 32 (r.slot.val + 1)) :
    let t := setFields n r.slot (BitVec.ofNat 32 (r.slot.val + 1))
      (if r.slot.val = 0 then 1 else 0) (if r.slot.val = 1 then 1 else 0)
      (if r.slot.val = 1 then 1 else 0)
    EmptyFiles t ∧ Fields t r.slot ∧ memLoad t 0x20d1f4 32 = BitVec.ofNat 32 (r.slot.val + 2) :=
  ⟨(empty.of_clear zero f).setFields _ _ _ _ _,setFields_initial r n zero next⟩

end Kernel.Proofs.Registry
