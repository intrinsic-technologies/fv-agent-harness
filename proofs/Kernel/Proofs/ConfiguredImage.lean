import Kernel.Spec.Guarantees.Configured
import Kernel.Proofs.Image
import Kernel.Proofs.LoaderSpanMemory

namespace Kernel.Proofs.Configured
open X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable (d : Destination)

theorem size : (configuredBytes d).size = baseImage.size := Array.size_ofFn

theorem byte (i : Nat) :
    baByte (configuredBytes d) i =
      if configurable i then baByte d.bytes (i - filterOffset) else baByte baseImage i := by
  by_cases lt : i < baseImage.size
  · unfold baByte
    rw [dite_eq_left (by rw [size]; exact lt), dite_eq_left lt,
      ByteArray.getElem_eq_getElem_data]
    unfold configuredBytes
    rw [Array.getElem_ofFn]
    rfl
  · have outside : ¬ configurable i := by
      rw [baseImage_size] at lt
      unfold configurable filterOffset
      omega
    rw [ite_eq_right outside, baByte, baByte, dite_eq_right lt,
      dite_eq_right (by rw [size]; exact lt)]

theorem fixed (i : Nat) (h : ¬ configurable i) :
    baByte (configured d).kernelBytes i = baByte Kernel.Spec.PinnedKernel.pinnedKernel.kernelBytes i :=
  (byte d i).trans (ite_eq_right h)

private theorem pinnedBlock : ∀ i : Fin 24,
    baByte baseImage (filterOffset + i.val) = baByte testDestination.bytes i.val := by
  simp only [baseImage_byte]
  decide +kernel

theorem block (i : Nat) (hi : i < 24) :
    baByte (configuredBytes d) (filterOffset + i) = baByte d.bytes i := by
  rw [byte, Nat.add_sub_cancel_left]
  split
  · rfl
  · rename_i h
    rw [pinnedBlock ⟨i, hi⟩]
    unfold configurable at h
    have cases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 22 ∨ i = 23 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem get {b : ByteArray} {i : Nat} (h : i < b.size) :
    baByte b i = b[i] := dite_eq_left h

theorem pinnedBytes : configuredBytes testDestination = baseImage := by
  apply ByteArray.ext_getElem (size _)
  intro i hi hj
  rw [← get hi, ← get hj, byte]
  split
  · rename_i h
    unfold configurable at h
    have eq := pinnedBlock ⟨i - filterOffset, by omega⟩
    dsimp only at eq
    rw [Nat.add_sub_of_le (by omega)] at eq
    exact eq.symm
  · rfl

theorem pinned : configured testDestination = Kernel.Spec.PinnedKernel.pinnedKernel := by
  unfold configured
  rw [pinnedBytes]
  rfl

theorem headers : SameHeaders (configuredBytes d) := by
  letI : NetworkConfig := ⟨d⟩
  exact pinnedHeaders

theorem load (m : Ram) :
    loadElf64 (configured d).kernelBytes c6iMetalLayout.kernelCode m =
      some (loadSegments (configuredBytes d) m, KernelLinkMap.pinned.elfEntryPc) :=
  (headers d).load m

theorem contents (m : Ram) :
    LoaderSpan.Contents (loadSegments (configuredBytes d) m)
      KernelLinkMap.pinned.filterCfgAddr d.bytes := by
  apply LoaderSpan.Contents.of_bytes
  · change 0x20c3c0 + 24 ≤ 2^64
    decide
  intro i hi
  change i < 24 at hi
  change peek _ (BitVec.ofNat 64 0x20c3c0 + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add]
  have a := addr_nat (n := 0x20c3c0 + i) (by omega)
  rw [peek_loadSegments _ _ _ (.inr (.inl (by unfold inRO; omega))), a,
    show 0x20c3c0 + i - 0x1ff000 = filterOffset + i by unfold filterOffset; omega,
    block d i hi]
  exact congrArg some (dite_eq_left hi)

theorem kernelImage : KernelImage (configured d) d := by
  letI : NetworkConfig := ⟨d⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,loadSegments (configuredBytes d) {},load d {},abi_static {},pad_static {},
    (contents d {}).read,clock_static {}⟩

end Kernel.Proofs.Configured
