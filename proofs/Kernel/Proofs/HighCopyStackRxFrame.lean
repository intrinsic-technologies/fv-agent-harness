import Kernel.Proofs.HighCopyStackRxBlocks
import Kernel.Proofs.RunServiceCopy

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Checked.Ena Kernel.Spec.PageTable
open Direct.RunService (source)
open Kernel.Proofs.Direct.SlotModel.HighCopy.Rx (Called Repost scratch)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {pkt : RxCompletion} {va cap : Addr} {x y z t a : View} {D : Addr → Prop}

def rxCount (pkt : RxCompletion) (cap : Addr) := bump (min pkt.len cap.toNat)
abbrev RxWindow (pkt : RxCompletion) (cap : Addr) :=
  Window (source pkt).toNat (rxCount pkt cap).toNat
abbrev RxJournal (pkt : RxCompletion) (va cap : Addr) (m : Ram) :=
  Direct.HighCopy.RxLog m 0 va (source pkt) (rxCount pkt cap).toNat

theorem rxCount_nat (pkt : RxCompletion) (cap : Addr) :
    (rxCount pkt cap).toNat = min pkt.len cap.toNat := by
  apply addr_nat
  have := cap.isLt
  omega

structure RxStart (pkt : RxCompletion) (va cap : Addr) (x : View) : Prop where
  pc : x.pc = 0x2097c5
  sp : x.regs[4] = 0x123fed0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = bump pkt.len
  r12 : x.regs[12] = source pkt
  dest : memLoad x.ram 0x123fed0 64 = va
  proc : memLoad x.ram 0x123fed8 64 = Transport.proc lm 0
  size : memLoad x.ram 0x123fee0 64 = cap

structure RxEntry (pkt : RxCompletion) (va cap : Addr) (x y : View) : Prop where
  request : SlotModel.UserCopy.Bulk.Request x.ram true 0 va (rxCount pkt cap) 0x123fe80 0x2097e5 y
  src : y.regs[2] = source pkt
  bx : y.regs[3] = rxCount pkt cap
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  frame : Frame (fun p => ¬ Window 0x123fec8 8 p) x.ram y.ram

theorem RxStart.called (start : RxStart pkt va cap x) (layout : Direct.UserMap.LayoutWords x.ram)
    (count : a.regs[3] = rxCount pkt cap) (keep : KeepsRegs [0,3] x.regs a.regs)
    (ram : a.ram = x.ram) (call : Called a y) : RxEntry pkt va cap x y := by
  have fr : Frame (fun p => ¬ Window 0x123fec8 8 p) x.ram y.ram := by
    rw [call.ram,ram]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩
  refine ⟨⟨⟨call.pc,call.sp,scratch.inside,?_,by decide⟩,?_,?_,call.count.trans count,?_,?_,
    by decide,by decide⟩,?_,(call.keep 3 (by decide) (by decide)).trans count,?_,?_,fr⟩
  · rw [call.ram]
    exact (WordAt.write _ _ _).read
  · rw [call.proc,ram]
    exact start.proc
  · change y.regs[6] = va
    rw [call.dest,ram,start.dest]
  · apply layout.frame
    refine fr.mono ?_
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Window
    omega
  · refine fr.mono ?_
    intro p hp
    have := UserState.pages_area _ p hp
    unfold BootPT.area at this
    unfold Window
    omega
  · exact call.src.trans ((keep 12 (by decide) (by decide)).trans start.r12)
  · exact (call.keep 13 (by decide) (by decide)).trans (keep 13 (by decide) (by decide))
  · exact (call.keep 14 (by decide) (by decide)).trans (keep 14 (by decide) (by decide))

abbrev RxResult (pkt : RxCompletion) (va cap : Addr) (y z : View) :=
  Direct.UserCopy.Bulk.Result true 0 va (source pkt) (rxCount pkt cap) 0x123fe80 0x2097e5 y z

noncomputable def rxAnswer (m : Ram) (pkt : RxCompletion) (va cap : Addr) : Addr :=
  if Direct.UserCopy.Access.result m true 0 va (rxCount pkt cap) = 0
  then rxCount pkt cap else 0xfffffffffffffff2

structure RxReturn (pkt : RxCompletion) (va cap : Addr) (x t : View) : Prop where
  pc : t.pc = 0x209817
  sp : t.regs[4] = 0x123fed0
  r13 : t.regs[13] = x.regs[13]
  r14 : t.regs[14] = x.regs[14]
  saved : Frame (Window 0x123fee8 56) x.ram t.ram
  counters : Frame (Window 0x62a9e8 4) x.ram t.ram
  answer : t.regs[0] = rxAnswer x.ram pkt va cap

theorem RxEntry.repost (entry : RxEntry pkt va cap x y) (post : RxResult pkt va cap y z)
    (branch : Repost z t) : RxReturn pkt va cap x t := by
  have fr : Frame (fun p => ¬ Window 0x123fe70 96 p ∧ p.toNat < 2^32) x.ram t.ram := by
    rw [branch.ram]
    refine (entry.frame.mono ?_).trans (post.frame.mono ?_)
    · intro p hp
      unfold Window at hp ⊢
      omega
    · intro p hp
      refine ⟨?_,fun hit => Nat.not_le.mpr hp.2 (Direct.UserCopy.Bulk.slot_high (i := 0) hit)⟩
      change ¬ Window 0x123fe70 88 p
      unfold Window at hp ⊢
      omega
  refine ⟨branch.pc,(branch.keep 4 (by decide) (by decide)).trans post.sp,
    (branch.keep 13 (by decide) (by decide)).trans (post.r13.trans entry.r13),
    (branch.keep 14 (by decide) (by decide)).trans (post.r14.trans entry.r14),
    fr.mono ?_,fr.mono ?_,?_⟩
  · intro p hp; unfold Window at hp ⊢; omega
  · intro p hp; unfold Window at hp ⊢; omega
  · unfold rxAnswer
    rw [branch.answer,post.bx,entry.bx,post.result,
      Direct.UserCopy.Access.result_frame entry.request.frame]

theorem RxReturn.actual (out : RxReturn pkt va cap x t) (same : Direct.HighCert.Matches D t a) :
    RxReturn pkt va cap x a := by
  refine ⟨same.pc.trans out.pc,?_,?_,?_,out.saved.trans (same.direct.mem.mono ?_),
    out.counters.trans (same.direct.mem.mono ?_),?_⟩
  · rw [same.regs,out.sp]
  · rw [same.regs,out.r13]
  · rw [same.regs,out.r14]
  · intro p hp
    apply Workspace.input
    unfold Workspace
    unfold Window at hp
    omega
  · intro p hp
    apply SlotModel.Workspace.input
    left
    unfold Window at hp
    omega
  · rw [same.regs,out.answer]

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
