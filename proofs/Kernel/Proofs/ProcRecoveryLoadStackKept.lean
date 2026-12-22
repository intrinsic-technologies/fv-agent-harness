import Kernel.Proofs.ProcRecoveryLoadSelect
import Kernel.Proofs.RoleLoaderMapState

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open UserMap RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def outsideStackLeaves (i : Fin 16) (p : Addr) : Prop :=
  Window ((c6iMetalLayout.slotPml4 i).toNat + 0x3000) (8 * 16384) p ∧
  ¬ Window ((c6iMetalLayout.slotPml4 i).toNat + 0x3000 + 8 * 0x3ef0) (8 * 256) p

structure StackKept (i : Fin 16) (m n : Ram) : Prop where
  prior : ∀ va, Small va → Mapped m i va → Mapped n i va
  fetch : Frame (Window (c6iMetalLayout.slotBase i).toNat 0x2000007) m n
  pteFrame : Frame (Window ((c6iMetalLayout.slotPml4 i).toNat + 0x3000) 0x10008) m n
  other : Frame (outsideStackLeaves i) m n

variable {i : Fin 16} {s sp ret va : Addr} {m n t : Ram} {j k : Nat} {x y : View}

theorem StackKept.trans (h : StackKept i m n) (g : StackKept i n t) : StackKept i m t :=
  ⟨fun a small old => g.prior a small (h.prior a small old),h.fetch.trans g.fetch,
    h.pteFrame.trans g.pteFrame,h.other.trans g.other⟩

theorem StackKept.frame (h : StackKept i m n) : Frame (data i) m n := by
  refine h.fetch.mono ?_
  intro p hp
  unfold data Window at hp
  unfold Window
  omega

theorem StackKept.write (i : Fin 16) (stack : CommitStack s) (fit : j+8 ≤ 40)
    (m : Ram) (v : Addr) : StackKept i m (memStore m (s + bump j) v) := by
  have f := stack_store stack fit m v
  have := stack.hi
  refine ⟨fun _ sm mapped => mapped.frame sm (f.mono ?_),f.mono ?_,f.mono ?_,f.mono ?_⟩
  · intro p hp
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold Window
    omega
  · intro p hp
    have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
    unfold Window at hp ⊢
    omega
  · intro p hp
    have := (BootPT.slot_bounds i).1
    unfold Window at hp ⊢
    omega
  · intro p hp
    have := (BootPT.slot_bounds i).1
    unfold outsideStackLeaves Window at hp
    unfold Window
    omega

theorem StackKept.page (c : MapCaller i (stackPage k) sp ret x) (hk : k < 256)
    (post : MapPost i (stackPage k) sp ret x y) : StackKept i x.ram y.ram := by
  have start : (c6iMetalLayout.slotBase i).toNat + 0x2000007 ≤
      (frameBase i (stackPage k)).toNat := by
    rw [c.small.frame_nat,stackPage_nat (by omega)]
    omega
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  have := c.hi
  have := c.bottom_nat
  have := (c.small.pte_write i).1
  have := count_nat i
  refine ⟨post.prior,post.frame.mono ?_,post.frame.mono ?_,post.frame.mono ?_⟩
  · intro p hp
    unfold Window at hp
    unfold offMap Window
    omega
  · intro p hp
    obtain ⟨lo,hi⟩ := BootPT.slot_bounds i
    unfold slotPtStride at hi
    have := stack_pte i hk
    unfold Window at hp
    unfold offMap Window
    omega
  · intro p hp
    obtain ⟨lo,hi⟩ := BootPT.slot_bounds i
    unfold slotPtStride at hi
    have := stack_pte i hk
    unfold outsideStackLeaves Window at hp
    unfold offMap Window
    omega

theorem StackKept.byte (h : StackKept i m n)
    (lo : 0x100000000 ≤ va.toNat) (hi : va.toNat < 0x102000000) :
    peek n (physical i va) = peek m (physical i va) := by
  have small : Small va := ⟨lo,by omega⟩
  apply h.frame
  unfold data Window
  rw [physical_nat i small]
  omega

theorem StackKept.mappedByte (h : StackKept i m n) (tree : UserState.Tree n i)
    (lo : 0x100000000 ≤ va.toNat) (hi : va.toNat < 0x102000000)
    (mapped : Mapped m i va) {v : UInt8} (read : peek m (physical i va) = some v) :
    userMappedByte n va.toNat v i := by
  have small : Small va := ⟨lo,by omega⟩
  exact ⟨true,physical i va,(h.prior va small mapped).byte small tree.holds,
    (h.byte lo hi).trans read⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
