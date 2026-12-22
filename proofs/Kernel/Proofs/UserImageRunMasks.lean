import Kernel.Proofs.UserImageRunNext
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.UserMapRunMasks

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem ip20bc80 : Site 0x20bc80 (PrepCert.Form.testByteX 0x40 0xc6 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testByteX_raw 0x40 0xc6 1 (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20bd14 : Site 0x20bd14 (PrepCert.Form.testByteX 0x41 0xc7 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testByteX_raw 0x41 0xc7 1 (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20bc90 : Site 0x20bc90 (UserMap.and64 0x48 0xc6) :=
  ⟨UserMap.and64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20bd24 : Site 0x20bd24 (UserMap.and64 0x49 0xc7) :=
  ⟨UserMap.and64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {s d : Fin 16} {x y : View} {p i : Nat}

theorem flat_apart (ne : s ≠ d) (hp : p = 3 ∨ p = 35) (hi : i < 16384) :
    Separate (flat d p i) 8 (flat s p i) 8 := by
  have apart := c6iMetalLayout_slotTables.2.2.2.2.2 s d ne
  unfold PhysRange.disjoint LayoutConfig.slotTables slotPtStride at apart
  dsimp only at apart
  have src := cell_geometry s (p := p+i/512) (by omega) (col i)
  have dst := cell_geometry d (p := p+i/512) (by omega) (col i)
  rw [flat_cell,flat_cell]
  unfold Separate
  omega

theorem mask_word {b flags : Addr} (aligned : b.toNat % 4096 = 0) (below : b.toNat < 2^52)
    (lo : flags.toNat < 4096) : (b ||| flags) &&& 0xffffffffff000#64 = b := by
  have low : b.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',aligned]
  have high : b.extractLsb' 52 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt below]
  have fh : flags.extractLsb' 12 52 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt lo]
  bv_kernel

theorem mask_small (s : Fin 16) (hi : i < 16384) :
    (small s i ||| 0x67#64) &&& 0xffffffffff000#64 = small s i := by
  rw [small_base]
  obtain ⟨_,inside,below⟩ := base4K_geometry s (k := i/512) (by omega) (col i)
  exact mask_word inside.1 below (by decide)

theorem mask_large (s : Fin 16) (hi : i < hugePages s) :
    (large s i ||| 0xe7#64) &&& 0xffffffffff000#64 = large s i := by
  rw [large_base]
  obtain ⟨_,inside,below⟩ := base2M_geometry s ((large_fit s i).mpr hi)
  have ha : (base2M s (i/512) (col i)).toNat % 0x200000 = 0 := inside.1
  exact mask_word (by omega) below (by decide)

theorem small_set (b : Addr) (af : Bool) :
    condHolds 4#4 (testSpec af ((b ||| 0x67#64).setWidth 8) 1#8) = false := by
  change (((b ||| 0x67#64).setWidth 8 &&& 1#8) == 0#8) = false
  bv_kernel

theorem large_set (b : Addr) (af : Bool) :
    condHolds 4#4 (testSpec af ((b ||| 0xe7#64).setWidth 8) 1#8) = false := by
  change (((b ||| 0xe7#64).setWidth 8 &&& 1#8) == 0#8) = false
  bv_kernel

end Kernel.Proofs.Direct.UserImage
