import Kernel.Proofs.ProcessRunTrapIdentity
import Kernel.Proofs.ProcessRunFpCopy
import Kernel.Proofs.FxStateFrames

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {x y z : View} {rs : Regs}

theorem FpReady.mxcsr (h : FpReady rs p c x y) :
    memLoad y.ram (entryAddr c + 24) 32 = memLoad x.ram (entryAddr p + 24) 32 := by
  apply memLoad_congr
  intro i hi
  have off (a : Addr) : a + 24 + BitVec.ofNat 64 i = a + bump (24+i) := by
    exact (BitVec.add_assoc _ _ _).trans (congrArg (a + ·) (BitVec.ofNat_add 24 i).symm)
  rw [off,off]
  change (peek y.ram (entryAddr c + bump (24+i))).getD 0 =
    (peek x.ram (entryAddr p + bump (24+i))).getD 0
  rw [h.copied _ (by omega)]
  rfl

theorem FpReady.valid (h : FpReady rs p c x y) (parent : FxState.ValidSlot x.ram p) :
    FxState.ValidSlot y.ram c := by
  change FxState.ValidMXCSR (memLoad y.ram (entryAddr c + 24) 32)
  rw [h.mxcsr]
  exact parent

theorem FpReady.counter (h : FpReady rs p c x y) :
    Frame (Window 0x20d1f4 4) x.ram y.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold Window at *
  rw [entry_nat]
  constructor <;> omega

theorem FpReady.source (h : FpReady rs p c x y) :
    Frame (Window (procTF p).toNat 176) x.ram y.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold Window at *
  rw [procTF_nat] at hq
  rw [entry_nat]
  by_cases eq : p.val = c.val <;> constructor <;> omega

theorem ChildContext.fp (h : ChildContext rs p c y z) :
    Frame (FxState.Save.region c) y.ram z.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold FxState.Save.region Window at hq
  rw [FxState.slot_nat] at hq
  unfold outsideFields offIdentity OutsideTF Window
  rw [procTF_nat]
  refine ⟨?_,?_,?_⟩ <;> omega

def childOutside (c : Fin 16) (q : Addr) : Prop :=
  ¬ Window (0x20d210 + 912*c.val) 716 q ∧ ¬ Window 0x20d1f4 4 q ∧ ¬ Window 0x123fee0 16 q

structure ForkChild (rs : Regs) (p c : Fin 16) (x z : View) : Prop where
  pc : z.pc = 0x20153c
  sp : z.regs[4] = 0x123fef0
  regs : ForkLocals rs p c z.regs
  saved : ForkSaved rs z.ram
  prepared : Prepared z.ram c (memLoad x.ram 0x20d1f4 32)
  bound : PidBound z.ram
  ppid : memLoad z.ram (fieldAddr c 696) 32 = memLoad x.ram (fieldAddr p 692) 32
  valid : FxState.ValidSlot z.ram c
  zero : WordAt z.ram (procTF c + 112) 0
  words : ∀ j, j < 22 → j ≠ 14 → WordAt z.ram (cell (procTF c) j)
    (memLoad x.ram (cell (procTF p) j) 64)
  frame : Frame (childOutside c) x.ram z.ram

theorem FpReady.child (a : FpReady rs p c x y) (h : ChildContext rs p c y z)
    (parent : FxState.ValidSlot x.ram p) : ForkChild rs p c x z := by
  have pid : memLoad y.ram 0x20d1f4 32 = memLoad x.ram 0x20d1f4 32 :=
    a.counter.load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨h.pc,h.sp,h.regs,h.saved,pid ▸ h.prepared,h.bound,h.ppid.trans ?_,
    (a.valid parent).frame h.fp,h.zero,?_,?_⟩
  · exact a.roles.load (role_inside p (by decide) (by decide))
  · intro j hj ne
    have inside : Inside (Window (procTF p).toNat 176) (procTF p) 176 :=
      ⟨(Schedule.procTF_inside p).1,(Schedule.procTF_inside p).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
    have eq : memLoad y.ram (cell (procTF p) j) 64 = memLoad x.ram (cell (procTF p) j) 64 :=
      a.source.load (inside.sub (8*j) 8 (by omega))
    rw [← eq]
    exact h.words j hj ne
  · refine Frame.trans (a.frame.mono ?_) (h.frame.mono ?_)
    · intro q hq
      unfold childOutside Window at hq
      unfold Window
      rw [entry_nat]
      constructor <;> omega
    · intro q hq
      unfold childOutside Window at hq
      unfold OutsideTF outsideFields offIdentity Window
      rw [procTF_nat]
      refine ⟨?_,?_,?_⟩ <;> omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
