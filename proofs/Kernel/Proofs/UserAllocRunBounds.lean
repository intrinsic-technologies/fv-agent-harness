import Kernel.Proofs.ProcessRunFrame
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open ProcessRun (fieldAddr field_nat RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def brkStart (m : Ram) (i : Fin 16) := memLoad m (fieldAddr i 0x2e8) 64
def brkCur (m : Ram) (i : Fin 16) := memLoad m (fieldAddr i 0x2f0) 64

structure BrkBounds (m : Ram) (i : Fin 16) : Prop where
  lo : 0x100000000 ≤ (brkStart m i).toNat
  order : (brkStart m i).toNat ≤ (brkCur m i).toNat
  hi : (brkCur m i).toNat ≤ 0x102000000

variable {m n : Ram} {i j : Fin 16} {a p : Addr}

theorem BrkBounds.copy (h : BrkBounds m i) (start : brkStart n j = brkStart m i)
    (cur : brkCur n j = brkCur m i) : BrkBounds n j :=
  ⟨by rw [start]; exact h.lo,by rw [start,cur]; exact h.order,by rw [cur]; exact h.hi⟩

def brkArea (i : Fin 16) (p : Addr) := Window (0x20d210 + 912*i.val + 0x2e8) 16 p

theorem BrkBounds.frame (h : BrkBounds m i) (hf : Frame (brkArea i) m n) :
    BrkBounds n i := by
  apply h.copy
  · apply hf.load
    unfold Inside brkArea Window
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  · apply hf.load
    unfold Inside brkArea Window
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

def kept (i : Fin 16) (p : Addr) :=
  ¬ Window 0x123fe18 256 p ∧
  ¬ Window (0x20d210 + 912 * i.val + 0x2f0) 16 p ∧
  ¬ Window ((c6iMetalLayout.slotPml4 i).toNat + 3*4096) (64*4096) p ∧
  ¬ (c6iMetalLayout.slotRange i).contains p

theorem kept.low (i : Fin 16) (lo : p.toNat < 0x123fe18)
    (other : ¬ Window (0x20d210 + 912 * i.val + 0x2f0) 16 p) : kept i p := by
  have tbl := (BootPT.slot_bounds i).1
  exact ⟨fun hp => by unfold Window at hp; omega,other,
    fun hp => by unfold Window at hp; omega,
    fun hp => by have := UserState.slot_high hp; omega⟩

theorem kept.role (i : Fin 16) (r : RoleBytes p) : kept i p := by
  obtain ⟨j,h⟩ := r
  unfold Window at h
  apply kept.low i (by omega)
  unfold Window
  omega

theorem kept.caller (i : Fin 16) (r : Window 0x123ff18 0xe8 p) : kept i p := by
  have tbl := (BootPT.slot_bounds i).1
  unfold Window at r
  unfold kept Window
  refine ⟨by omega,by omega,by omega,fun hp => ?_⟩
  have := UserState.slot_high hp
  omega

theorem kept.other_tree (ne : i ≠ j) (b : SlotInit.pages j p) : kept i p := by
  have disj := c6iMetalLayout_slotTables.2.2.2.2.2 i j ne
  have hj := BootPT.slot_bounds j
  unfold PhysRange.disjoint LayoutConfig.slotTables slotPtStride at disj
  dsimp only at disj
  have lo := hj.1
  have hi : (c6iMetalLayout.slotPml4 j).toNat + 0x48000 ≤ 0x2090000 := hj.2
  unfold SlotInit.pages Window at b
  unfold kept Window
  refine ⟨by omega,by omega,by omega,fun hp => ?_⟩
  have := UserState.slot_high hp
  omega

end Kernel.Proofs.Direct.UserAlloc
