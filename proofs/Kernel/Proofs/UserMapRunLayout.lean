import Kernel.Proofs.PagingLayout
import Kernel.Spec.Guarantees.Transport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def layoutArea := Window 0x20d020 0x180

structure LayoutWords (m : Ram) : Prop where
  base : ∀ s : Fin 16, WordAt m (0x20d020 + BitVec.ofNat 64 (8*s.val)) (c6iMetalLayout.slotBase s)
  size : ∀ s : Fin 16, WordAt m (0x20d0a0 + BitVec.ofNat 64 (8*s.val)) (bump (c6iMetalLayout.slotSize s))
  slot : ∀ s : Fin 16, WordAt m (0x20d120 + BitVec.ofNat 64 (8*s.val)) (c6iMetalLayout.slotPml4 s)

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {a : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem field_area (s : Fin 16) (lo : 0x20d020 ≤ a.toNat) (hi : a.toNat ≤ 0x20d120) :
    Inside layoutArea (a + BitVec.ofNat 64 (8*s.val)) 8 := by
  apply Inside.plus
  · omega
  · omega
  intro p l h
  unfold layoutArea Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem field_inputs (s : Fin 16) (lo : 0x20d020 ≤ a.toNat) (hi : a.toNat ≤ 0x20d120) :
    Inside Inputs (a + BitVec.ofNat 64 (8*s.val)) 8 := by
  apply (field_area s lo hi).mono
  intro p hp
  right; right; left
  unfold layoutArea Window at hp
  unfold inData
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LayoutWords.frame (h : LayoutWords m) (hf : Frame layoutArea m n) : LayoutWords n :=
  ⟨fun s => (h.base s).frame hf (field_area s (by decide) (by decide)).byte,
   fun s => (h.size s).frame hf (field_area s (by decide) (by decide)).byte,
   fun s => (h.slot s).frame hf (field_area s (by decide) (by decide)).byte⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem base_bytes : ∀ s : Fin 16, ∀ i : Fin 8,
    Paging.byteAtAddress (0x20d020 + BitVec.ofNat 64 (8*s.val) + BitVec.ofNat 64 i.val) =
      octet (c6iMetalLayout.slotBase s) i.val := by decide +kernel

omit [Kernel.Proofs.NetworkConfig] in
theorem size_bytes : ∀ s : Fin 16, ∀ i : Fin 8,
    Paging.byteAtAddress (0x20d0a0 + BitVec.ofNat 64 (8*s.val) + BitVec.ofNat 64 i.val) =
      octet (bump (c6iMetalLayout.slotSize s)) i.val := by decide +kernel

theorem LayoutWords.boot (hb : Booted pin w e b) : LayoutWords b.cpu.external := by
  refine ⟨fun s => Paging.layout_word hb ?_ ?_ (base_bytes s),
    fun s => Paging.layout_word hb ?_ ?_ (size_bytes s), (Paging.LayoutWords.boot hb).slot⟩
  all_goals
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem proc_slot64 : ∀ s : Fin 16,
    0x823ee08fb823ee09#64 *
      (Transport.proc KernelLinkMap.pinned s - 0x20d210#64).sshiftRight 4 = bump s.val :=
  by decide +kernel

end Kernel.Proofs.Direct.UserMap
