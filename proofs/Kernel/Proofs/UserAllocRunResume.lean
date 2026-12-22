import Kernel.Proofs.UserAllocRunDecision
import Kernel.Proofs.UserAllocRunEpilogue
import Kernel.Proofs.UserAllocRunRangeReturn
import Kernel.Proofs.UserAllocRunRangeCost

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Unmap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserAlloc.Unmap (Call stack stack_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s : Fin 16} {x y z : View} {pc ret len v : Addr} {m n : Ram}

theorem savedFrame (h : Frame (fun p => ¬ Window 0x123fee0 16 p) m n) :
    Frame (Window 0x123fef8 40) m n := by
  apply h.mono
  intro p a
  unfold Window at a ⊢
  omega

theorem rejected (s : Fin 16) (h : Direct.UserAlloc.Unmap.Check x 0x20bb31 v y)
    (ra : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 6 y (Returned s x 0xffffffffffffffea) := by
  refine restore ⟨h.pc_eq,h.sp,h.r12,h.r13,savedFrame h.frame,?_⟩ ra h.err
  apply EffectOn.scratch
  refine ((stack_frame x).mono ?_).trans (h.frame.mono ?_)
  all_goals
    intro p hp
    unfold Window at hp ⊢
    omega

theorem afterRange (c : Call x pc ret len y) (r : RangeDone s 0x123fed8 ret y z) :
    Epilogue s x ret z := by
  refine ⟨r.pc,r.sp,(r.regs 12 (by decide) (by decide)).trans c.r12,
    (r.regs 13 (by decide) (by decide)).trans c.r13,?_,?_⟩
  · apply (savedFrame c.frame).trans
    apply r.mem.frame.mono
    intro p win
    have tbl := (BootPT.slot_bounds s).1
    have base := (SlotMap.table_geometry s (p := 3) (by decide)).1
    have cnt := Direct.UserMap.count_nat s
    unfold Window at win
    unfold rangeFree scratchFree outside Direct.UserMap.leaves Window
    simp only [BitVec.reduceToNat]
    omega
  · have prior : EffectOn s x.ram y.ram := EffectOn.scratch (callScratch c)
    refine ⟨prior.frame.trans (r.mem.frame.mono ?_),fun img => r.mem.image (prior.image img)⟩
    intro p hp
    refine ⟨?_,hp.2⟩
    have sep := hp.1
    unfold scratchFree Window
    simp only [BitVec.reduceToNat]
    unfold Window at sep
    omega

theorem endSmall (c : Call x 0x205520 0x20bacc len y)
    (r : RangeDone s 0x123fed8 0x20bacc y z) (ra : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 8 z (Returned s x 0) := smallSuccess (afterRange c r) ra

theorem endHuge (c : Call x 0x207a70 0x20bb2f len y)
    (r : RangeDone s 0x123fed8 0x20bb2f y z) (ra : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 7 z (Returned s x 0) := success (afterRange c r) ra

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Unmap
