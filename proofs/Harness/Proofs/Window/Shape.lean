import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Startup.Pages

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

theorem limits : extent = 67108864 ∧ startVA = 4294967296 ∧ pages = 16384 := by decide

set_option maxRecDepth 16384 in
theorem small : (∀ i, Fits lowSlotFixture i) ∧ Apart lowSlotFixture := by decide

set_option maxRecDepth 16384 in
theorem large : (∀ i, Fits c6iMetalLayout i) ∧ Apart c6iMetalLayout := by decide

variable {l : LayoutConfig} {i j : Fin 16} {va pa : Address}
variable {a : Home} {live : Present}

theorem translates :
    (view a live).vaToPa va = some pa ↔
      IsMapped live va.toNat ∧ word a.data (va.toNat-startVA) = pa := by
  simp only [view]
  split <;> simp_all

theorem exact_address (m : (view a live).vaToPa va = some pa) :
    pa.toNat = a.data * 4096 + (va.toNat-startVA) ∧
    pa.toNat % 4096 = va.toNat % 4096 := by
  have := limits
  obtain ⟨⟨low,high,_⟩,rfl⟩ := translates.mp m
  have := a.small
  simp only [word,BitVec.toNat_ofNat]
  omega

theorem unique_byte {u : Address} (m : (view a live).vaToPa va = some pa)
    (m' : (view a live).vaToPa u = some pa) : va = u := by
  have := (exact_address m).1
  have := (exact_address m').1
  have := (translates.mp m).1.1
  have := (translates.mp m').1.1
  apply BitVec.eq_of_toNat_eq
  omega

end JobChannel.Startup.Window
