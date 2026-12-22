import Kernel.Proofs.UserImageRunSlotSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserImage.Page (Loop Post saved)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

structure Caller (s ret dst d src a : Addr) (x : View) : Prop where
  pc : x.pc = 0x206f90
  sp : x.regs[4] = s+8
  dstArg : x.regs[7] = d
  srcArg : x.regs[6] = a
  dest : BusMemory.High dst d 4096
  source : BusMemory.High src a 4096
  separate : Separate d 4096 a 4096
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret
  backed : ∀ i, i < 4096 →
    (peek x.ram (a + bump i)).isSome ∧ (peek x.ram (d + bump i)).isSome

end UserImage.Page

slot_rule UserImage.Page.enter
slot_rule UserImage.Page.Loop.high
slot_rule UserImage.Page.Loop.read
slot_rule UserImage.Page.Loop.backed
slot_rule UserImage.Page.Loop.advance
slot_rule UserImage.Page.Loop.tail
slot_rule UserImage.Page.Loop.log

namespace UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserImage.Page (Loop Post saved)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
variable {s ret dst d src a : Addr} {x y : View}

theorem restore (h : Caller s ret dst d src a x) (l : Loop s dst d src a x 512 y) :
    Cert 2 y (Post s ret d a x) := by
  have bound := h.stack.1
  have high := h.dest.lo
  have low : Inside Workspace s 8 :=
    ⟨by omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have top : Inside Inputs s 8 := low.mono fun _ => Workspace.input
  have below : Inside (fun p => ¬Window d.toNat (8*512) p) s 16 :=
    ⟨bound,h.stack.2.1,fun p _ hi => by unfold Window; omega⟩
  have first : Inside (fun p => ¬Window d.toNat (8*512) p) s 8 :=
    ⟨low.1,low.2.1,fun p lo hi => below.2.2 p lo (by omega)⟩
  have last : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have old : memLoad y.ram s 64 = x.regs[5] := by
    rw [l.outside.load first,saved,word64_at]
  have second : Inside (fun p => ¬Window d.toNat (8*512) p) (s+8) 8 :=
    below.sub 8 8 (by decide)
  have get : memLoad y.ram (s+8) 64 = ret := by
    rw [l.outside.load second,saved,read_past _ _ _ _ _ ?_,h.fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have pc : y.pc = 0x206fe4 := l.pc
  apply Cert.atPc pc
  slot_step ip206fe4 with []
  · rw [l.stack]; exact top
  refine Cert.retTo ip206fe5 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.stack] using last
  · simpa [View.sp,View.reg,l.stack] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,l.copied,?_⟩
  · simp [View.put,View.sp,View.reg,l.stack,BitVec.add_assoc]
  · intro j hj free
    simp at free
    obtain ⟨r0,r1,r2,r4,r6⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,l.stack,old]
    · simp [View.put,Ne.symm r4,Ne.symm bp]
      exact l.regs j hj (by simp [r0,r1,r2,r4,bp,r6])
  · refine Frame.trans ?_ (l.outside.mono fun _ hp => hp.1)
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

end UserImage.Page

slot_rule UserImage.Page.cycle
slot_rule UserImage.Page.kcopy_page

namespace UserImage
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserImage (Invoked Slice journal Returned)
open Kernel.Proofs.Direct.SlotModel.HighCert (Track)
open UserRun (SlotBacked)
variable {s d : Fin 16} {x y : View} {ret a b : Addr}

theorem Invoked.copy (h : Invoked ret b a x y) (target : ret.toNat < 2^30)
    (src : Slice s a 4096) (dst : Slice d b 4096) (ne : s ≠ d)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    Track (fun _ => False) (journal d) 2577 y (Returned ret b a x) := by
  have caller : Page.Caller 0x123fe50#64 ret (HighCopy.kva b) b (HighCopy.kva a) a y := by
    refine ⟨h.pc,h.sp,h.dst,h.src,dst.high,src.high,src.separate dst ne,
      by slot_guard [],target,?_,?_⟩
    · rw [h.mem]
      exact word64_at _ _ _
    · intro j hj
      rw [h.high (a+bump j) (src.high.byte hj).1,h.high (b+bump j) (dst.high.byte hj).1]
      exact ⟨parent _ (src.byte hj),child _ (dst.byte hj)⟩
  refine (Page.kcopy_page caller (J := journal d) (D := fun _ => False)
    (fun _ hj _ _ => dst.byte hj)).weaken fun z q => ?_
  refine ⟨q.pc,q.sp,(h.regs.mono ?_).trans (q.regs.mono ?_),⟨?_,?_⟩⟩
  · simp
  · simp
  · intro j hj
    exact (q.copied j hj).trans (h.high _ (src.high.byte hj).1)
  · refine Frame.trans ?_ (q.frame.mono ?_)
    · rw [h.mem]
      exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
        fun _ hp lo hi => hp.1 (by simp only [BitVec.reduceToNat] at lo hi; unfold Window; omega)
    · intro p hp
      exact ⟨hp.2,fun hit => hp.1 (by simp only [Window,BitVec.reduceToNat] at hit ⊢; omega)⟩

end UserImage

end Kernel.Proofs.Direct.SlotModel
