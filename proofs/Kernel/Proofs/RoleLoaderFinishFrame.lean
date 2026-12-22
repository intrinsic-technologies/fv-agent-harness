import Kernel.Proofs.RoleLoaderTfClear
import Kernel.Proofs.RoleLoaderTail
import Kernel.Proofs.RoleLoaderMapped

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def FinishKeep (i : Fin 16) (p : Addr) :=
  ¬ Window 0x123fef0 16 p ∧ ¬ Registry.contextBytes i p

variable {w : InitialWorld} {i : Fin 16} {m n : Ram} {p : Addr} {k : Nat}

theorem FinishKeep.clear (h : FinishKeep i p) : TfKeep i p := by
  refine ⟨h.1,?_⟩
  have outside := h.2
  unfold Registry.contextBytes Window at outside
  rw [tf_nat]
  unfold Window
  omega

theorem FinishKeep.tail (h : FinishKeep i p) : OutsideTail i p := by
  have outside := h.2
  unfold Registry.contextBytes Window at outside
  refine ⟨⟨h.1,?_⟩,?_⟩
  · unfold ContextRegion SavedRegion Window
    omega
  · unfold Window
    omega

theorem FinishKeep.loading (i : Fin 16) (h : Registry.loadingBytes p) : FinishKeep i p := by
  have := Registry.loading_bounds h
  exact ⟨by unfold Window; omega,Registry.outside_context i h⟩

theorem FinishKeep.common (i : Fin 16) (h : Common p) : FinishKeep i p := by
  have := proc_nat i
  unfold Common Area at h
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem FinishKeep.memory (i : Fin 16) (h : Registry.bootBytes p) : FinishKeep i p := by
  have bounds := Registry.boot_bounds h
  have := proc_nat i
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem FinishKeep.pages (i : Fin 16) (h : SlotInit.pages i p) : FinishKeep i p := by
  have bounds := UserState.pages_area i p h
  unfold BootPT.area at bounds
  have := proc_nat i
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem FinishKeep.shared (h : AcrossRole i p) : FinishKeep i p := by
  have bounds := h.range
  have outside := h.other
  unfold Window at outside
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem FinishKeep.caller (i : Fin 16) (h : Window 0x123ff18 184 p) : FinishKeep i p := by
  have := proc_nat i
  unfold Window at h
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem TfKeep.saved (h : SavedImageBytes i p) : TfKeep i p := by
  have := proc_nat i
  unfold SavedImageBytes Window at h
  unfold TfKeep Window
  rw [tf_nat]
  omega

theorem TfKeep.top (i : Fin 16) : Inside (TfKeep i) 0x123ff10 8 := by
  have := proc_nat i
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold TfKeep Window
  rw [tf_nat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem RoleData.finish (d : RoleData w k m) (f : Frame (FinishKeep i) m n)
    (pres : Present n) : RoleData w k n :=
  d.frame (f.mono fun _ => FinishKeep.common i)
    (d.rows.frame (f.mono fun _ => FinishKeep.loading i))
    (d.memory.frame (f.mono fun _ => FinishKeep.memory i)) pres

end Kernel.Proofs.Direct.RoleLoader
