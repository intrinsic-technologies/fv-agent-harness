import Kernel.Proofs.SlotContents
import Kernel.Proofs.PageBackingData
import Kernel.Proofs.PagingSites

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

structure LayoutWords (m : Ram) : Prop where
  root : WordAt m 0x20d010 0x1a00000
  slot : ∀ s : Fin 16, WordAt m (0x20d120 + BitVec.ofNat 64 (8*s.val)) (c6iMetalLayout.slotPml4 s)

def byteAtAddress (p : Addr) : UInt8 := pinnedByte (p.toNat - 0x1ff000)

theorem layout_word (hb : Booted pin w e b) {a v : Addr}
    (lo : 0x20d000 ≤ a.toNat) (hi : a.toNat+8 ≤ 0x20d208)
    (bytes : ∀ i : Fin 8, byteAtAddress (a + BitVec.ofNat 64 i.val) = octet v i.val) :
    WordAt b.cpu.external a v := by
  intro i h
  have addr := addr_sum a i (by omega)
  rw [PageBacking.data_prefix hb (by unfold inData; omega) (by omega),atPhysical,equiv_reader]
  rw [ofFile_fixed ((a + BitVec.ofNat 64 i).toNat - 0x1ff000) (by unfold configurable filterOffset; omega)]
  exact congrArg some (bytes ⟨i,h⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem slots_bytes : ∀ s : Fin 16, ∀ i : Fin 8,
    byteAtAddress (0x20d120 + BitVec.ofNat 64 (8*s.val) + BitVec.ofNat 64 i.val) =
      octet (c6iMetalLayout.slotPml4 s) i.val := by decide +kernel

theorem LayoutWords.boot (hb : Booted pin w e b) : LayoutWords b.cpu.external := by
  refine ⟨layout_word hb (by decide) (by decide) (by decide +kernel),fun s =>
    layout_word hb ?_ ?_ (slots_bytes s)⟩
  all_goals
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LayoutWords.frame (h : LayoutWords m) (hf : Frame inData m n) : LayoutWords n := by
  refine ⟨h.root.frame hf ?_,fun s => (h.slot s).frame hf ?_⟩
  · intro i hi
    unfold inData
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · intro i hi
    have a := addr_sum (0x20d120 : Addr) (8*s.val) (by simp only [BitVec.reduceToNat]; omega)
    simp only [BitVec.reduceToNat] at a
    unfold inData
    rw [addr_sum _ _ (by omega)]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LayoutWords.source (h : LayoutWords m) (boot : BootPT.Ready m) (uc : UcWalk.Slots m) :
    SlotInit.Source m :=
  ⟨h.root,h.slot,boot.high.1,boot.low.2.1,uc.nicPtr,uc.uartPtr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem disjoint {s t : Fin 16} {p : Addr} (ne : s ≠ t) (hs : SlotInit.pages s p) :
    ¬ SlotInit.pages t p := by
  intro ht
  have d := c6iMetalLayout_slotTables.2.2.2.2.2 s t ne
  have a := hs.bounds
  have b := ht.bounds
  unfold PhysRange.disjoint at d
  unfold PhysRange.contains at a b
  omega

end Kernel.Proofs.Direct.Paging
