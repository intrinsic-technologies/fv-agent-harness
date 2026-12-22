import Kernel.Proofs.DmaRunDestroyPollStores
import Kernel.Proofs.DmaRunDestroyPollRead
import Kernel.Proofs.SysCallAdminReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {z : View} {h : Nat}

theorem saveHeader (handler : KernelHandler w e sig) (inv : RB w e z h 0x209ea0 b) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c =>
      RB w e z h 0x209ea3 c ∧ replyWord c = (view b).regs[1]) := by
  refine (repSeg handler inv.toRep
    (storeHeaderA (fun _ hp => PollArea.area (PollP.area hp)) inv.ip inv.si)).weaken ?_
  rintro _ c ⟨rc,kc,y,⟨ip,regs,fr,word⟩,my⟩
  refine ⟨⟨⟨inv.toRep.afterSeg rc kc ip my regs fr,by rw [my.regs,regs]; exact inv.bx,
    by rw [my.regs,regs]; exact inv.tag,by rw [my.regs,regs]; exact inv.ax⟩,
    by rw [my.regs,regs]; exact inv.si⟩,?_⟩
  exact (my.mem.load (n := 64) (inputArea (b := 0x123fe50) (by decide) (by decide))).trans word

theorem secondRead (handler : KernelHandler w e sig) (hh : h < 13)
    (inv : RA w e z h 0x209e94 b) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c =>
      RA w e z h 0x209e9c c ∧ (view c).regs[1] = (view b).regs[1]) := by
  refine (replyProbe (pc' := 0x209e9c) handler inv.toRep inv.ax ip209e94 (worde94 hh)
    (by decide) (acqWin hh (by decide +kernel))).weaken ?_
  rintro _ c ⟨rc,kc,ip,keep,fr⟩
  exact ⟨⟨inv.toRep.afterProbe rc kc ip keep fr (by decide) (by decide) (by decide),
    (keep 3 (by decide) (by decide)).trans inv.bx,(keep 8 (by decide) (by decide)).trans inv.tag,
    (keep 0 (by decide) (by decide)).trans inv.ax⟩,keep 1 (by decide) (by decide)⟩

theorem replySample (handler : KernelHandler w e sig) (hh : h < 13) (inv : PAt w e z h 0x209e7d b)
    (tag : memLoad (view b).ram 0x123fe10 64 = bump h)
    (ptr : memLoad (view b).ram 0x123fe08 64 = 0x123fe50) :
    Resume.PlanCost e sig (PollTick w e sig) 21 k b (fun l c =>
      RC w e (view b) h 0x209eef c ∧ ∃ t a, Span e sig (DmaRun.AcqCheck e sig) k b t a ∧
        Span e sig (DmaRun.AcqCheck e sig) t a l c ∧
        replyWord c = memLoad a.cpu.external (bump (Direct.NicAdmin.slot h)) 64) := by
  refine (pseg handler inv.ready inv.state (replySetupA inv.ip hh inv.bp tag)).history.bind (m := 17) ?_
  rintro j1 c1 ⟨p01,_,rc1,kc1,_,_,y1,⟨p1,ax1,di1,r81,keep1,ram1⟩,my1⟩
  have s1 : RA w e (view b) h 0x209e8c c1 :=
    ⟨⟨rc1,kc1,my1.pc.trans p1,by rw [my1.regs,keep1 4 (by decide) (by decide)]; exact inv.sp,
      by rw [my1.regs,keep1 5 (by decide) (by decide)]; exact inv.bp,by rw [my1.regs]; exact di1,
      fun p hp => (my1.mem p hp.1).trans (by rw [ram1])⟩,
      by rw [my1.regs,keep1 3 (by decide) (by decide)]; exact inv.bx,by rw [my1.regs]; exact r81,
      by rw [my1.regs]; exact ax1⟩
  refine (readHeader handler hh s1).bind (m := 16) ?_
  rintro j2 c2 ⟨s2,t,a,pre,last,word⟩
  refine (secondRead handler hh s2).history.bind (m := 15) ?_
  rintro j3 c3 ⟨p23,_,s3,cx⟩
  have ptr3 : memLoad (view c3).ram 0x123fe08 64 = 0x123fe50 := by
    refine (s3.frame.load ⟨by decide,by decide,fun p lo hi => ⟨inputArea (n := 8) (by decide)
      (by decide) |>.2.2 p lo hi,fun w => by unfold Window at w; simp at lo hi; omega,
      fun w => by unfold Window at w; simp at lo hi; omega⟩⟩).trans ptr
  refine (pseg handler s3.ready s3.state (pointerA s3.ip s3.bp ptr3)).history.bind (m := 14) ?_
  rintro j4 c4 ⟨p34,_,rc4,kc4,_,_,y4,⟨p4,si4,keep4,ram4⟩,my4⟩
  have k4 (r : Nat) (hr : r < 32) (n6 : r ≠ 6) : (view c4).regs[r] = (view c3).regs[r] := by
    rw [my4.regs]; exact keep4 r hr (by simp [n6])
  have s4 : RB w e (view b) h 0x209ea0 c4 :=
    ⟨⟨⟨rc4,kc4,my4.pc.trans p4,(k4 4 (by decide) (by decide)).trans s3.sp,
      (k4 5 (by decide) (by decide)).trans s3.bp,(k4 7 (by decide) (by decide)).trans s3.di,
      s3.frame.trans fun p hp => (my4.mem p hp.1).trans (by rw [ram4]; rfl)⟩,
      (k4 3 (by decide) (by decide)).trans s3.bx,(k4 8 (by decide) (by decide)).trans s3.tag,
      (k4 0 (by decide) (by decide)).trans s3.ax⟩,by rw [my4.regs]; exact si4⟩
  refine (saveHeader handler s4).history.bind (m := 13) ?_
  rintro j5 c5 ⟨p45,_,s5,copy⟩
  refine (replyTail handler hh s5).history.weaken ?_
  rintro l c ⟨p5,_,out,same⟩
  exact ⟨out,t,a,(acqSpan p01).trans pre,
    last.trans (acqSpan (((p23.trans p34).trans p45).trans p5)),
    same.trans (copy.trans ((k4 1 (by decide) (by decide)).trans (cx.trans word)))⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
