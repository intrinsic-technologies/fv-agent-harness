import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Loader
import Kernel.Proofs.Read
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.Destination

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.PacketFilter
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def imm (p : Addr) : Prop := inText p ∨ inRO p
def Immutable (r : Ram) : Prop := ∀ p, imm p → peek r p = some (atPhysical p)

theorem Immutable.frame {r r' : Ram} (hr : Immutable r) (h : Frame imm r r') :
    Immutable r' := fun p hp => (h p hp).trans (hr _ hp)

theorem loaded_immutable (r : Ram) : Immutable (loaded r) := by
  intro p h
  exact peek_loaded_file _ _ (h.imp_right Or.inl)

private theorem ro_index (i : Nat) : ElfReadOnlyLoad image i ↔ i = 0 ∨ i = 1 := by
  unfold ElfReadOnlyLoad
  rw [image_count]
  by_cases h : i < 3
  · have ix : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases ix with rfl | rfl | rfl
    · simp only [image_text]; decide
    · simp only [image_ro]; decide
    · simp only [image_data]; decide
  · exact iff_of_false (fun x => h x.1) (by omega)

theorem executable_iff (p : Addr) : ElfExecutableAddr pin.kernelBytes p ↔ inText p := by
  change ElfExecutableAddr image p ↔ _
  constructor
  · rintro ⟨i, hro, h⟩
    rcases (ro_index i).mp hro with rfl | rfl
    · rw [image_text] at h
      exact h.2
    · rw [image_ro] at h
      exact False.elim ((by decide : roSeg.isExecutable ≠ true) h.1)
  · intro h
    refine ⟨0,(ro_index 0).mpr (.inl rfl),?_⟩
    rw [image_text]
    exact ⟨rfl,h⟩

theorem immutable_byte (p : Addr) (v : UInt8) (h : ElfReadOnlyByte pin.kernelBytes p v) :
    imm p ∧ v = atPhysical p := by
  change ElfReadOnlyByte image p v at h
  obtain ⟨i,off,ro,h⟩ := h
  rcases (ro_index i).mp ro with rfl | rfl
  · rw [image_text] at h
    obtain ⟨ho,ha,hv⟩ := h
    change p = BitVec.ofNat 64 (0x200000+off) at ha
    change v = baByte image (0x1000+off) at hv
    subst p
    change off < 0xbd97 at ho
    refine ⟨.inl ?_,?_⟩
    · unfold inText
      rw [addr_nat (by omega)]
      omega
    · refine hv.trans (congrArg (baByte image) ?_)
      rw [addr_nat (by omega)]
      omega
  · rw [image_ro] at h
    obtain ⟨ho,ha,hv⟩ := h
    change p = BitVec.ofNat 64 (0x20c000+off) at ha
    change v = baByte image (0xd000+off) at hv
    subst p
    change off < 0x578 at ho
    refine ⟨.inr ?_,?_⟩
    · unfold inRO
      rw [addr_nat (by omega)]
      omega
    · refine hv.trans (congrArg (baByte image) ?_)
      rw [addr_nat (by omega)]
      omega

theorem Immutable.spec {r : Ram} (hr : Immutable r) (p : Addr) (v : UInt8)
    (h : ElfReadOnlyByte pin.kernelBytes p v) : PhysicalMemory.read r p = some v := by
  obtain ⟨hi,hv⟩ := immutable_byte p v h
  exact (hr p hi).trans (congrArg some hv.symm)

theorem peek_window {r : Ram} {a n : Nat} (hlo : 0x1ff000 ≤ a)
    (hhi : a+n ≤ 2^64) (h : ∀ p : Addr, a ≤ p.toNat → p.toNat < a+n →
      peek r p = some (atPhysical p))
    (i : Nat) (hi : i < n) :
    peek r (BitVec.ofNat 64 a + BitVec.ofNat 64 i) =
      some (ofFile (a-0x1ff000+i)) := by
  rw [← BitVec.ofNat_add]
  have hn := addr_nat (n := a+i) (by omega)
  rw [h _ (by omega) (by omega), atPhysical, hn, equiv_reader]
  rw [show a + i - 0x1ff000 = a - 0x1ff000 + i by omega]

theorem routerByte (i : Fin 6) :
    atPhysical (0x20c3c0 + BitVec.ofNat 64 i.val) =
      baByte selectedDestination.router.toBytes i.val := by
  obtain ⟨k,lt⟩ := i
  change atPhysical (BitVec.ofNat 64 0x20c3c0 + BitVec.ofNat 64 k) =
    baByte selectedDestination.router.toBytes k
  rw [← BitVec.ofNat_add, atPhysical, addr_nat (by omega), equiv_reader]
  rw [show 0x20c3c0 + k - 0x1ff000 = filterOffset+k by unfold filterOffset; omega]
  rw [ofFile, ite_eq_left (by unfold configurable; omega), Nat.add_sub_cancel_left]
  generalize selectedDestination = d
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem peek_fixed_window {r : Ram} {a n : Nat} (hlo : 0x1ff000 ≤ a)
    (hhi : a+n ≤ 2^64) (h : ∀ p : Addr, a ≤ p.toNat → p.toNat < a+n →
      peek r p = some (atPhysical p))
    (fixed : ∀ i < n, ¬ configurable (a-0x1ff000+i)) (i : Nat) (hi : i < n) :
    peek r (BitVec.ofNat 64 a + BitVec.ofNat 64 i) =
      some (pinnedByte (a-0x1ff000+i)) := by
  rw [peek_window hlo hhi h i hi, ofFile_fixed _ (fixed i hi)]

theorem abi_static (m : Ram) : ramReadU64 (loaded m) 0x20d1c8#64 = 0xfe000000#64 := by
  have bytes := peek_fixed_window (r := loaded m) (a := 0x20d1c8) (n := 8) (by decide) (by decide)
    (fun p h₁ h₂ => peek_loaded_file m p (.inr (.inr (by unfold inData; omega))))
    (by unfold configurable filterOffset; omega)
  exact (read_word8_of_peek _ _ _ bytes).trans (by decide +kernel)

theorem pad_static (m : Ram) :
    ramReadBytes (loaded m) 0x20d1d8#64 24 = littleEndianBytes 0 24 := by
  have bytes := peek_fixed_window (r := loaded m) (a := 0x20d1d8) (n := 24) (by decide) (by decide)
    (fun p h₁ h₂ => peek_loaded_file m p (.inr (.inr (by unfold inData; omega))))
    (by unfold configurable filterOffset; omega)
  exact (read_slice_of_peek _ _ _ _ bytes).trans (by decide +kernel)

theorem clock_static (m : Ram) : ramReadU64 (loaded m) 0x20d200#64 = 2900#64 := by
  have bytes := peek_fixed_window (r := loaded m) (a := 0x20d200) (n := 8) (by decide) (by decide)
    (fun p h₁ h₂ => peek_loaded_file m p (.inr (.inr (by unfold inData; omega))))
    (by unfold configurable filterOffset; omega)
  exact (read_word8_of_peek _ _ _ bytes).trans (by decide +kernel)

end Kernel.Proofs.Direct
