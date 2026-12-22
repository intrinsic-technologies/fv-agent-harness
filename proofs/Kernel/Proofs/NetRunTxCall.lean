import Kernel.Proofs.NetRunTxGuard
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.DwordCompareOnline

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.SlotModel.DwordCompare

variable {x y z : View}

def copyStack : Addr := 0x123feb0

theorem copyArea : Area copyStack 80 := ⟨by decide,by decide⟩

structure AtCopy (x y : View) : Prop where
  pc : y.pc = 0x205970
  sp : y.regs[4] = 0x123fef8
  proc : y.regs[7] = x.regs[7]
  dest : y.regs[6] = 0x1620000
  src : y.regs[2] = x.regs[6]
  size : y.regs[1] = x.regs[3]
  keep : KeepsRegs [1,2,4,6] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fef8 (0x2094fe#64)

theorem copyCall (ip : x.pc = 0x2094ee) (sp : x.regs[4] = 0x123ff00) :
    Cert 4 x (AtCopy x) := by
  apply Cert.atPc ip
  slot_step ip2094ee with []
  slot_step ip2094f1 with []
  slot_step ip2094f6 with []
  refine Cert.call ip2094f9 0x205970 0x2094fe (by decide +kernel) rfl (by decide) rfl ?_ ?_
  · simp [View.sp,View.reg,sp]
    exact copyArea.inside.sub 72 8 (by decide)
  · apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [View.sp,View.put,View.reg,sp]
    · simp [View.put]
    · simp [View.put]
    · simp [View.put]
    · simp [View.put]
    · intro j hj keep
      simp at keep
      simp [View.put,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]
    · simp [View.sp,View.reg,sp]

theorem AtCopy.frame (h : AtCopy x y) :
    Frame (fun p => ¬ Window 0x123fef8 8 p) x.ram y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

structure ToCopy (x y : View) : Prop where
  request : UserCopy.Bulk.Request x.ram false 0 x.regs[6] x.regs[2] copyStack 0x2094fe y
  dest : y.regs[6] = 0x1620000
  bx : y.regs[3] = x.regs[2]
  r15 : y.regs[15] = x.regs[15]
  saved : TxSaved x.regs 0x123ff00 0x200cae y.ram
  frame : Frame (fun p => ¬ Window 0x123fef8 32 p) x.ram y.ram

theorem enterCopy (ip : x.pc = 0x2094b0) (call : NetCall x)
    (up : memLoad x.ram 0x62a9d8 32 ≠ 0) (fit : Fits x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) : Cert 17 x (ToCopy x) := by
  refine (txBegin ip call up).bind (m := 9) ?_
  intro a entry
  refine (checkLength entry.pc).bind (m := 4) ?_
  intro b checked
  have n : a.regs[2] = x.regs[2] := entry.keep 2 (by decide) (by decide)
  have pc := checked.pc
  rw [n,ite_eq_left fit] at pc
  have sp := (checked.keep 4 (by decide) (by decide)).trans entry.sp
  refine (copyCall pc sp).weaken ?_
  intro y c
  have fr : Frame (fun p => ¬ Window 0x123fef8 32 p) x.ram y.ram := by
    have ca : Frame (fun p => ¬ Window 0x123fef8 8 p) a.ram y.ram := checked.ram ▸ c.frame
    refine Frame.trans (entry.frame.mono ?_) (ca.mono ?_)
    all_goals intro p h; unfold Window at h ⊢; omega
  have len := checked.len.trans n
  refine ⟨⟨⟨c.pc,c.sp,copyArea.inside,?_,by decide⟩,?_,?_,c.size.trans len,?_,?_,
    by decide,by decide⟩,c.dest,(c.keep 3 (by decide) (by decide)).trans len,?_,?_,fr⟩
  · rw [c.ram]
    exact (WordAt.write _ _ _).read
  · exact c.proc.trans ((checked.keep 7 (by decide) (by decide)).trans
      ((entry.keep 7 (by decide) (by decide)).trans call.proc))
  · exact c.src.trans ((checked.keep 6 (by decide) (by decide)).trans
      (entry.keep 6 (by decide) (by decide)))
  · exact layout.frame (fr.mono (by intro p h; unfold Direct.UserMap.layoutArea Window at h; unfold Window; omega))
  · refine fr.mono ?_
    intro p hp
    have addr : 0x1240000 ≤ (c6iMetalLayout.slotPml4 0).toNat := by decide +kernel
    unfold SlotInit.pages Window at hp
    unfold Window
    omega
  · exact (c.keep 15 (by decide) (by decide)).trans ((checked.keep 15 (by decide)
      (by decide)).trans (entry.keep 15 (by decide) (by decide)))
  · apply entry.saved.frame txArea
    have ca : Frame (fun p => ¬ Window 0x123fef8 8 p) a.ram y.ram := checked.ram ▸ c.frame
    apply ca.mono
    intro p hp
    change Window (0x123ff00+8) 24 p at hp
    unfold Window at hp ⊢
    omega

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
