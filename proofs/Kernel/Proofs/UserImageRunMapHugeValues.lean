import Kernel.Proofs.UserImageRunMapHugeAccess
import Kernel.Proofs.UserMapRunValues
import Kernel.Proofs.UserStateMapped

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf SlotMap Kernel.Spec.World
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.HighCert (PublicTrack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def HugeValues (s : Fin 16) (i : Nat) (m n : Ram) :=
  ∀ (t : Fin 16) (a : Nat) (u : UInt8), userMappedByte n a u t ↔
    if t = s ∧ a / hugePageSize = (cursor2M i).toNat / hugePageSize ∧
      UserAlloc.emptyAt m s 35 i = true then u = 0 else userMappedByte m a u t

structure HugeMapped (s : Fin 16) (i : Nat) (ret : Addr) (x y : View) : Prop
    extends HugeMapPost s i ret x y where
  values : HugeValues s i x.ram y.ram
  existing : ¬UserAlloc.emptyAt x.ram s 35 i = true → y.ram = hugeSaved x

variable {s t : Fin 16} {i : Nat} {m n : Ram} {x y z : View} {ret : Addr}
variable {w : InitialWorld} {D : Addr → Prop}

theorem HugeEffects.fresh_values (h : HugeEffects s i m n) (hi : i < hugePages s)
    (image : UserState.Image m) (miss : UserAlloc.emptyAt m s 35 i = true) :
    HugeValues s i m n := by
  intro t a u
  by_cases bound : a < 2^64
  · let v := BitVec.ofNat 64 a
    have addr : v.toNat = a := addr_nat bound
    rw [← addr]
    by_cases eq : t = s ∧ v.toNat / hugePageSize = (cursor2M i).toNat / hugePageSize
    · obtain ⟨rfl,same⟩ := eq
      rw [ite_eq_left ⟨rfl,same,miss⟩]
      exact h.new_value hi miss same u
    rw [ite_eq_right (fun e => eq ⟨e.1,e.2.1⟩)]
    exact h.other_value hi (image.slots t) eq u
  · have ne : a / hugePageSize ≠ (cursor2M i).toNat / hugePageSize := by
      have := (cursor2M i).isLt
      unfold hugePageSize
      omega
    rw [ite_eq_right (fun e => ne e.2.1)]
    exact iff_of_false (fun h => bound (Direct.UserMap.value_bound h))
      (fun h => bound (Direct.UserMap.value_bound h))

theorem hugeSaved_values (image : UserState.Image x.ram)
    (hit : ¬UserAlloc.emptyAt x.ram s 35 i = true) : HugeValues s i x.ram (hugeSaved x) := by
  intro t a u
  rw [ite_eq_right (fun h => hit h.2.2)]
  apply (image.focus t).value_frame
  apply (hugeSaved_frame x).mono
  intro p hp
  have := hp.bounds
  unfold Window
  omega

theorem HugeTested.hit_exact (a : HugeTested s i x y) (h : MappedCall s ret x)
    (hi : i < hugePages s) (image : UserState.Image x.ram) (back : UserRun.SlotBacked x.ram s)
    (hit : ¬UserAlloc.emptyAt x.ram s 35 i = true) : Cert 9 y (HugeMapped s i ret x) := by
  have ret := huge_return h (a.pc.trans (ite_eq_right hit)) a.sp (a.regs.mono (by simp))
    (by rw [a.mem]; exact Frame.refl _)
  refine ret.weaken ?_
  rintro z ⟨r,mem⟩
  have eq := mem.trans a.mem
  have ef : HugeEffects s i x.ram z.ram := by
    rw [eq]
    exact HugeEffects.present hi image back hit
  exact ⟨⟨r,ef,by rw [eq]; exact h.hugeLayout,ef.outside.mono (fun _ => offHuge.kept hi),
    ef.outside.mono (fun _ => offHuge.above hi)⟩,
    by rw [eq]; exact hugeSaved_values image hit,fun _ => eq⟩

end Kernel.Proofs.Direct.SlotModel.UserImage
