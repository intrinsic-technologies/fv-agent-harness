import Kernel.Proofs.UserAllocRunBrkCommit
import Kernel.Proofs.UserAllocRunRangeCost
import Kernel.Proofs.UserAllocRunRangeReturn

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds indexOf4K kept)
open Kernel.Proofs.Direct.UserMap (current)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ShrinkCall (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x205520
  sp : y.regs[4] = 0x123fed8
  proc : y.regs[7] = entryAddr s
  bx : y.regs[3] = entryAddr s
  saved : y.regs[15] = x.regs[6]
  va : y.regs[6] = newTop x
  size : y.regs[2] = oldTop s x - newTop x
  ram : y.ram = memStore (stack x) 0x123fed8 0x20116c#64

variable {s : Fin 16} {x y z : View}

theorem callShrink (h : Rounded s x 0x20115e y) : Cert 4 y (ShrinkCall s x) := by
  apply Cert.atPc h.rip
  slot_step ip20115e with [h.proc]
  slot_step ip201161 with [h.arg]
  slot_step ip201164 with [h.future]
  refine Cert.call ip201167 0x205520 0x20116c (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [h.sp]; exact stack8 (by decide) (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp
  · simpa using h.proc
  · simp
  · simp
  · simpa using h.size
  · simp [h.ram,h.sp]

theorem ShrinkCall.scratch (h : ShrinkCall s x y) :
    Frame (fun p => ¬ Window 0x123fe18 256 p) x.ram y.ram := by
  rw [h.ram]
  refine Frame.afterWrite _ _ _ (stack_scratch x) (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window at hp
  omega

theorem ShrinkCall.caller (h : ShrinkCall s x y) (a : Arena s x.ram) :
    RangeCall s 0x123fec8 0x20116c y := by
  have inner := a.scratch h.scratch
  refine ⟨h.proc,inner.layout,⟨by decide,by decide⟩,h.sp,?_,by decide,inner.root⟩
  rw [h.ram]
  exact word64_at _ _ _

theorem ShrinkCall.afterRange (h : ShrinkCall s x y) (r : RangeDone s 0x123fec8 0x20116c y z) :
    Prepared s x z.ram := by
  have e : Unmap.EffectOn s x.ram y.ram := Unmap.EffectOn.scratch h.scratch
  refine ⟨?_,e.kept.trans (r.mem.frame.mono ?_),fun img => r.mem.image (e.image img)⟩
  · have before : Frame (Window 0x123fee8 56) (stack x) y.ram := by
      rw [h.ram]
      refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
      intro p hp _ hi
      simp only [BitVec.reduceToNat] at hi
      unfold Window at hp
      omega
    apply before.trans
    apply r.mem.frame.mono
    intro p win
    have tbl := (BootPT.slot_bounds s).1
    have base := (SlotMap.table_geometry s (p := 3) (by decide)).1
    have cnt := Direct.UserMap.count_nat s
    unfold Window at win
    unfold rangeFree scratchFree outside Direct.UserMap.leaves Window
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp
    refine ⟨?_,outside_kept s hp⟩
    have sep := hp.1
    unfold scratchFree Window
    simp only [BitVec.reduceToNat]
    unfold Window at sep
    omega

theorem afterShrink (h : ShrinkCall s x y) (r : RangeDone s 0x123fec8 0x20116c y z) :
    Cert 1 z (Commit s x) := by
  have proc := (r.regs 3 (by decide) (by decide)).trans h.bx
  have saved := (r.regs 15 (by decide) (by decide)).trans h.saved
  apply Cert.atPc r.pc
  slot_step ip20116c with [saved]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.afterRange (z := z) r⟩
  · simpa using r.sp
  · simpa using proc
  · simp

def shrinkCost (s : Fin 16) (x : View) :=
  4 + ((plain4K s (indexOf4K (newTop x)) (indexOf4K (oldTop s x)) x.ram +
    if current x.ram s then 2 else 0) + 1)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
