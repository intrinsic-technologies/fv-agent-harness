import Kernel.Proofs.DmaRunDestroyPollReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NanoTime (mhz)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat} {r : Addr}

def PollSuccess (h : Nat) (b c : PlatformState) : Prop :=
  DmaRun.Polling h b → (view c).regs[0].setWidth 32 ≠ 0 →
    c.nic.dev.adminHead = h+1 ∧ c.nic.dev.ctrl.failed = false ∧ c.nic.dev.ctrl.adminTail = none

theorem replyReturnPoll (handler : KernelHandler w e sig) (hh : h < 13)
    (inv : PAt w e z h 0x209e7d b)
    (tag : memLoad (view b).ram 0x123fe10 64 = bump h)
    (ptr : memLoad (view b).ram 0x123fe08 64 = 0x123fe50)
    (ret : memLoad (view b).ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    ∃ n, Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c => Returned w e r (view b) c ∧ PollSuccess h b c) := by
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable (replySample (k := k) handler hh inv tag ptr)
    (S := fun _ c => Returned w e r (view b) c ∧ PollSuccess h b c) (by
    rintro j c1 ⟨rc1,t,a,pre,rest,word⟩
    have bx32 : (view c1).regs[3].setWidth 32 = 1 := by rw [rc1.bx]; rfl
    have tag32 : (view c1).regs[8].setWidth 32 = BitVec.ofNat 32 h := by
      have all : ∀ n : Fin 13, (bump n.val).setWidth 32 = BitVec.ofNat 32 n.val := by decide
      rw [rc1.tag]
      exact all ⟨h,hh⟩
    have buf : Inside Inputs (0x123fe50 : Addr) 64 := inputArea (by decide) (by decide)
    have plan2 := pseg (k := j) handler rc1.ready rc1.state
      (validateA (K := Kernel.Proofs.Direct.NetRun.DenialVisit.Widen PollP) rc1.ip rc1.si buf bx32
        tag32 hh)
    obtain ⟨m2,t2⟩ := RunGuardCold.Cost.bindVariable plan2.history
      (S := fun _ c => Returned w e r (view b) c ∧ PollSuccess h b c) (by
      rintro l c2 ⟨validate,_,rc2,kc2,_,_,y2,chk,my2⟩
      have pc2 : (view c2).pc = 0x209f18 := my2.pc.trans chk.pc
      have sp2 : (view c2).regs[4] = 0x123fe00 := by
        rw [my2.regs,chk.regs 4 (by decide) (by decide)]; exact rc1.sp
      have fr12 : Frame (fun p => Inputs p) (view c1).ram (view c2).ram :=
        fun p hp => (my2.mem p hp).trans (by rw [chk.ram])
      have frb2 : Frame (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p ∧ ¬ Window 0x123fe50 64 p)
          (view b).ram (view c2).ram :=
        rc1.frame.trans (fr12.mono fun _ hp => hp.1)
      have ret2 : memLoad (view c2).ram 0x123fe48 64 = r :=
        (frb2.load (saveInside (by decide) (by decide))).trans ret
      refine ⟨8,(pseg (k := l) handler rc2 kc2 (epiA (K := Kernel.Proofs.Direct.NetRun.DenialVisit.Widen PollP)
        pc2 sp2 ret2 low)).history.weaken ?_⟩
      rintro l3 c3 ⟨finish,_,rc3,kc3,_,_,y3,epi,my3⟩
      have sv (a : Addr) (lo : 0x123fe18 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fe50) :
          memLoad (view c2).ram a 64 = memLoad (view b).ram a 64 :=
        frb2.load (saveInside lo hi)
      have success : PollSuccess h b c3 := by
        intro initial nonzero
        have ok := chk.ok (by
          rw [my3.regs,epi.keep 0 (by decide) (by decide),my2.regs] at nonzero
          exact nonzero)
        have accepted : Direct.NicAdmin.Accepted a.cpu.external (bump (Direct.NicAdmin.slot h)) h :=
          DmaRun.acceptedWord word ok
        exact (initial.through pre).acceptedThrough accepted
          (rest.trans (acqSpan (validate.trans finish)))
      refine ⟨⟨rc3,kc3,my3.pc.trans epi.pc,by rw [my3.regs]; exact epi.sp,
        by rw [my3.regs,epi.bx,sv _ (by decide) (by decide)],
        by rw [my3.regs,epi.r12,sv _ (by decide) (by decide)],
        by rw [my3.regs,epi.r13,sv _ (by decide) (by decide)],
        by rw [my3.regs,epi.r14,sv _ (by decide) (by decide)],
        by rw [my3.regs,epi.r15,sv _ (by decide) (by decide)],
        by rw [my3.regs,epi.bp,sv _ (by decide) (by decide)],?_⟩,success⟩
      refine (frb2.mono fun p hp => ⟨hp.1,fun w => hp.2 (by unfold PollArea Window at *; omega),
        fun w => hp.2 (by unfold PollArea Window at *; omega)⟩).trans ?_
      exact fun p hp => (my3.mem p hp.1).trans (by rw [epi.ram]))
    exact ⟨_,t2⟩)
  exact ⟨_,total⟩

theorem pollReturnPoll (handler : KernelHandler w e sig) (hh : h < 13) (nz : mhz z.ram ≠ 0)
    (inv : PAt w e z h 0x209e50 b)
    (tag : memLoad z.ram 0x123fe10 64 = bump h)
    (ptr : memLoad z.ram 0x123fe08 64 = 0x123fe50)
    (ret : memLoad z.ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    ∃ n, Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c => Returned w e r z c ∧ PollSuccess h b c) := by
  obtain ⟨n0,loop⟩ := pollLoop (k := k) handler hh nz inv
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable loop.history
    (S := fun _ c => Returned w e r z c ∧ PollSuccess h b c) (by
    rintro j c ⟨span,_,hit | out⟩
    · have at' (a : Addr) (lo : 0x123fe00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
          memLoad (view c).ram a 64 = memLoad z.ram a 64 := hit.frame.load (loopInside lo hi)
      obtain ⟨n2,t2⟩ := replyReturnPoll (k := j) handler hh hit
        ((at' _ (by decide) (by decide)).trans tag) ((at' _ (by decide) (by decide)).trans ptr)
        ((at' _ (by decide) (by decide)).trans ret) low
      exact ⟨n2,t2.weaken fun ⟨out,ok⟩ => ⟨out.rebase hit.frame,
        fun p => ok (p.through (acqSpan span))⟩⟩
    · have at' (a : Addr) (lo : 0x123fe00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
          memLoad (view c).ram a 64 = memLoad z.ram a 64 := out.frame.load (loopInside lo hi)
      exact ⟨9,(timeoutReturn (k := j) handler out ((at' _ (by decide) (by decide)).trans ret)
        low).weaken fun ⟨res,ax⟩ => ⟨res.rebase out.frame,
          fun _ nz => (nz (by rw [ax]; rfl)).elim⟩⟩)
  exact ⟨_,total⟩

theorem postBellPoll (handler : KernelHandler w e sig) (hh : h < 13)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : (view b).pc = 0x209e16)
    (sp : (view b).regs[4] = 0x123fe00) (bp : (view b).regs[5] = 0x123fe40)
    (bx : (view b).regs[3] = 1) (ptr : (view b).regs[12] = 0x123fe50)
    (tag : (view b).regs[13] = bump h) (cnt : (view b).regs[14].setWidth 32 ≠ 0)
    (nz : mhz (view b).ram ≠ 0)
    (ret : memLoad (view b).ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    ∃ n, Resume.PlanCost e sig (PollTick w e sig) n k b (fun _ c => Returned w e r (view b) c ∧ PollSuccess h b c) := by
  have plan1 := pseg (k := k) handler ready state
    (pollStartA (dst := 0x123fe50) (fun _ hp => PollP.area hp) hh ip sp bp ptr tag cnt nz)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable plan1.history
    (S := fun _ c => Returned w e r (view b) c ∧ PollSuccess h b c) (by
    rintro j c1 ⟨span,_,rc1,kc1,_,_,y1,⟨c0,tick,post,prep⟩,my1⟩
    have ck (i : Nat) (hi : i < 32) (n0 : i ≠ 0) (n1 : i ≠ 1) (n2 : i ≠ 2) (n6 : i ≠ 6) :
        c0.regs[i] = (view b).regs[i] := post.regs i hi (by simp; omega)
    have pk (i : Nat) (hi : i < 32) (n0 : i ≠ 0) (n1 : i ≠ 1) (n2 : i ≠ 2) (n12 : i ≠ 12)
        (n13 : i ≠ 13) (n14 : i ≠ 14) : (view c1).regs[i] = c0.regs[i] := by
      rw [my1.regs]; exact prep.keep i hi (by simp; omega)
    have fr0 : Frame (fun p => ¬ Window 0x123fde8 24 p) (view b).ram c0.ram := post.frame
    have frs : Frame (fun p => Inputs p) y1.ram (view c1).ram := my1.mem
    have ramy : y1.ram = Direct.NicAdmin.Submit.scratch 0x123fe48 0x123fe50 h c0.ram := prep.ram
    have frb : Frame (fun p => Inputs p ∧ ¬ PollArea p) (view b).ram (view c1).ram := by
      refine (fr0.mono fun p hp => fun w => hp.2 (by unfold PollArea Window at *; omega)).trans ?_
      refine ((scratchFrame' 0x123fe50 h c0.ram).mono fun p hp => fun w =>
        hp.2 (by unfold PollArea Window at *; omega)).trans ?_
      rw [← ramy]
      exact frs.mono fun _ hp => hp.1
    have mem1 (a : Addr) (lo : 0x123fe00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
        memLoad (view c1).ram a 64 = memLoad y1.ram a 64 :=
      frs.load (inputArea lo hi)
    have mem0 (a : Addr) (lo : 0x123fe18 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
        memLoad y1.ram a 64 = memLoad (view b).ram a 64 := by
      rw [ramy]
      refine ((scratchFrame' 0x123fe50 h c0.ram).load ⟨by omega,by omega,fun p l u w => by
        unfold Window at w; omega⟩).trans ?_
      exact fr0.load ⟨by omega,by omega,fun p l u w => by unfold Window at w; omega⟩
    have inv : PAt w e (view c1) h 0x209e50 c1 :=
      ⟨rc1,kc1,my1.pc.trans prep.pc,
        by rw [pk 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),post.sp]; decide,
        by rw [pk 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),ck 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bp,
        by rw [pk 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),ck 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bx,
        by rw [my1.regs]; exact prep.owner,rfl,rfl,Frame.refl _⟩
    have tag1 : memLoad (view c1).ram 0x123fe10 64 = bump h := by
      rw [mem1 _ (by decide) (by decide),ramy]
      exact read_back _ _ _ (by decide) (by decide)
    have ptr1 : memLoad (view c1).ram 0x123fe08 64 = 0x123fe50 := by
      rw [mem1 _ (by decide) (by decide),ramy]
      unfold Direct.NicAdmin.Submit.scratch
      rw [read_past _ _ _ _ _ (by unfold Separate; decide)]
      exact read_back _ _ _ (by decide) (by decide)
    have ret1 : memLoad (view c1).ram 0x123fe48 64 = r := by
      rw [mem1 _ (by decide) (by decide),mem0 _ (by decide) (by decide)]; exact ret
    have nz1 : mhz (view c1).ram ≠ 0 := by
      have hm := Direct.NanoTime.mhz_input
      have m1 : memLoad (view c1).ram 0x20d200 64 = memLoad (view b).ram 0x20d200 64 :=
        frb.load ⟨hm.1,hm.2.1,fun p lo hi => ⟨hm.2.2 p lo hi,fun w => by
          unfold PollArea Window at w; simp at lo hi; omega⟩⟩
      unfold mhz at nz ⊢
      change memLoad (view c1).ram 0x20d200 64 ≠ 0
      rw [m1]; exact nz
    obtain ⟨n2,t2⟩ := pollReturnPoll (k := j) handler hh nz1 inv tag1 ptr1 ret1 low
    refine ⟨n2,t2.weaken fun ⟨out,ok⟩ => ⟨out.rebase2 (fun a lo hi => ?_) frb,
      fun p => ok (p.through (acqSpan span))⟩⟩
    rw [mem1 _ (by omega) (by omega),mem0 _ lo (by omega)])
  exact ⟨_,total⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
