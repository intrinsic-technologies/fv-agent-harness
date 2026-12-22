import Kernel.Proofs.SysTransitionTokenReturn
import Kernel.Proofs.UserCopyBoundedSuccess
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

/-- Memory invariants used by the checked copy. The caller chooses the destination freely. -/
structure Source (m : Ram) : Prop where
  base : pool m = 0x100000000
  fit : (size m).toNat ≤ 1024
  layout : Direct.UserMap.LayoutWords m
  tree : UserState.Tree m 0
  backed : UserRun.SlotBacked m 0
  present : ∀ j, j < (size m).toNat → (peek m (0x100000000 + bump j)).isSome

variable {x y z : View} {p : Addr} {v : UInt8}

theorem Copy.pages (h : Copy x y) : Frame (SlotInit.pages 0) x.ram y.ram := by
  refine h.frame.mono ?_
  intro p hp
  have lo := (BootPT.slot_bounds 0).1
  unfold SlotInit.pages Window at hp
  unfold Outside Window
  omega

theorem Copy.request (h : Copy x y) (entry : Entry x) (src : Source x.ram) :
    SlotModel.UserCopy.Bulk.Request x.ram true 0 x.regs[6] (size x.ram) 0x123fec0 0x200a9f y := by
  refine ⟨⟨h.pc,h.sp,?_,(h.words entry).1,by decide⟩,h.proc,h.dst,h.len,?_,h.pages,
    by decide,by decide⟩
  · slot_guard []
  · refine src.layout.frame (h.frame.mono ?_)
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Outside Window
    omega

theorem Copy.payload (h : Copy x y) (src : Source x.ram) {j : Nat}
    (lt : j < (size x.ram).toNat) :
    peek y.ram (0x100000000 + bump j) = peek x.ram (0x100000000 + bump j) := by
  have fit := src.fit
  apply h.frame
  unfold Outside Window bump
  rw [addr_sum _ _ (by change 0x100000000 + j < _; omega)]
  change ¬ (0x123ff08 ≤ 0x100000000 + j ∧ 0x100000000 + j < 0x123ff08+16)
  omega

theorem Copy.buffers (h : Copy x y) (src : Source x.ram) :
    Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable (fun _ => False) true 0 y.regs[2]
      0x100000000 (size x.ram) 0x123fec0 y.ram := by
  have fit := src.fit
  refine ⟨src.tree.frame h.pages,?_,?_,?_,?_,?_,by intro bad; contradiction⟩
  · refine src.backed.frame (h.frame.mono ?_)
    intro p hp
    have := UserState.slot_high hp
    unfold Outside Window
    omega
  · rw [h.pinned src.base]
    refine ⟨.inl ?_,?_⟩
    · apply Direct.HighCopy.pool (p := 0x100000000)
      · decide
      · change 0x100000000 + (size x.ram).toNat ≤ 0x100000000 + 43*2^30
        omega
    · intro j lt
      rw [h.payload src lt]
      exact src.present j lt
  · intro j lt dma
    unfold Direct.HighCert.Dma bump at dma
    rw [addr_sum _ _ (by change 0x100000000 + j < _; omega)] at dma
    simp only [BitVec.reduceToNat] at dma
    omega
  · change Separate 0x123feb0 96 0x100000000 (size x.ram).toNat
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · have bounds : 47*2^30 ≤ (c6iMetalLayout.slotBase 0).toNat ∧
        (c6iMetalLayout.slotBase 0).toNat + c6iMetalLayout.slotSize 0 ≤ 256*2^30 :=
      ⟨(c6iMetalLayout_slotBounds 0).1,(c6iMetalLayout_slotBounds 0).2.1⟩
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega

theorem Copy.guarded (h : Copy x y) (entry : Entry x) (src : Source x.ram) :
    CopyGuard.Entry 0 y :=
  .bulk (h.request entry src) fun _ _ => ⟨0x100000000,h.buffers src,by intro bad; contradiction⟩

abbrev Log (x : View) :=
  Direct.HighCopy.RxLog x.ram 0 x.regs[6] 0x100000000 (size x.ram).toNat

abbrev BodyResult (x : View) :=
  Direct.UserCopy.Bulk.Result true 0 x.regs[6] 0x100000000 (size x.ram) 0x123fec0 0x200a9f

theorem Copy.address (h : Copy x y) (src : Source x.ram) {i : Nat}
    (addr : userByteAddress y.ram 0 i true p) : userByteAddress x.ram 0 i true p := by
  have tables : Frame (c6iMetalLayout.slotTables 0).contains x.ram y.ram := by
    refine h.frame.mono ?_
    intro q hq
    have := UserState.slot_tables hq
    unfold Outside Window
    omega
  have walk : walkUserVa y.ram (c6iMetalLayout.slotPml4 0) i =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 0) i :=
    src.tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress at addr ⊢
  rw [walk] at addr
  exact addr

theorem Copy.log (h : Copy x y) (src : Source x.ram)
    (l : Direct.UserCopy.Bulk.journal true y.ram 0 x.regs[6] 0x100000000 (size x.ram).toNat p v) :
    Log x p v := by
  obtain ⟨i,lt,addr,read⟩ := l
  exact ⟨i,lt,h.address src addr,(h.payload src lt).symm.trans read⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
