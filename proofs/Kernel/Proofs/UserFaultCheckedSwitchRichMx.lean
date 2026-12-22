import Kernel.Proofs.UserFaultCheckedSwitchRich
import Kernel.Proofs.PrepCleanupFollowRichMx
import Kernel.Proofs.UserFaultCheckedSwitchProtectMx
import Kernel.Proofs.SysTransitionRetryReturn
import Kernel.Proofs.UserFaultCheckedSwitchTriple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (root Installed TrapSwitchCheck TrapSwitchReturn)
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp RetryFrame RetryOutside)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {base b : PlatformState} {idle flag : Bool} {first n : Nat} {ret : Addr} {u : Option (Fin 16)}

theorem retryRestoreRichMxPlan (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (backed : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (h : RetryFrame idle first n ret (view b))
    (pc : b.cpu.RIP = 0x20858a) (sp : b.cpu.GPR[4] = scanTop idle)
    (bit : b.cpu.GPR[15].setWidth 8 = setccSpec flag)
    (back : flag = true → RestoreRoot b.cpu.external u) :
    Resume.PlanCost e sig (RetryRich w e sig u) (if flag then 15 else 2) k b
      (fun _ c => RetryRestoredAt w e idle first n ret flag u b c ∧ c.cpu.MXCSR = b.cpu.MXCSR) := by
  have choice := Schedule.retrySp.choice idle
  cases flag with
  | false =>
    have bit0 : (view b).regs[15].setWidth 8 = 0 := bit.trans (by decide)
    have plan := PrepCleanup.followRichMx (k := k) (sig := sig) he ready backed seg
      (SysTransition.restore_skip (x := view b) pc bit0) (trapMatchesSelf (view b))
    show Resume.PlanCost e sig _ 2 k b _
    apply (plan.map (Q := RetryRich w e sig u) fun _ _ _ _ _ hit => Or.inl hit).weaken
    rintro l c ⟨rc,bc,sc,keep,data,cache,mc,y,⟨ypc,yregs,yram⟩,mt'⟩
    have mt := mt'.ordinary
    have regs : c.cpu.GPR = b.cpu.GPR := mt.regs.trans yregs
    have mem : Frame Inputs (view b).ram (view c).ram := by
      rw [← yram]
      exact mt.mem
    refine ⟨⟨rc,bc,sc,data,cache,fun sys => sys.transfer keep.regs,fun _ => keep,?_,
      mt.pc.trans ypc,by rw [regs]; exact sp,by rw [regs],
      by show c.cpu.CR3 = b.cpu.CR3; exact keep.root,mem.mono fun _ hp => hp.1⟩,mc⟩
    apply h.after (mem.mono fun _ hp => SysTransition.RetryStack.input choice hp)
    intro r _ _
    show c.cpu.GPR[r] = b.cpu.GPR[r]
    rw [regs]
  | true =>
    have back := back rfl
    have bit1 : (view b).regs[15].setWidth 8 = 1 := bit.trans (by decide)
    have plan := PrepCleanup.followRichMx (k := k) (sig := sig) he ready backed seg
      (SysTransition.restore_cert (idle := idle) pc sp bit1 back) (trapMatchesSelf (view b))
    show Resume.PlanCost e sig _ (12 + (2 + 1)) k b _
    refine (plan.map (Q := RetryRich w e sig u) fun _ _ _ _ _ hit => Or.inl hit).bind ?_
    rintro j a ⟨ha,ba,sa,ka,da,ca,ma,y,call,mt'⟩
    have mt := mt'.ordinary
    have m1 : Frame (RetryOutside idle) (view b).ram y.ram := by
      rw [call.mem]
      exact Schedule.retry_push_frame idle _ _
    have s1 : Frame (SysTransition.RetryStack (retrySp idle)) (view b).ram y.ram := by
      rw [call.mem]
      exact Schedule.retry_push_stack idle _ _
    have outA : Frame (RetryOutside idle) b.cpu.external a.cpu.external :=
      m1.trans (mt.mem.mono fun _ hp => hp.1)
    have stack : a.cpu.GPR[4] = retrySp idle := (congrArg (·[4]) mt.regs).trans call.top
    have inside : Inside Inputs (retrySp idle) 8 := by
      cases idle <;> simp [retrySp] <;> direct_bounds
    have area : Inside Inputs a.cpu.GPR[4] 8 := by rw [stack]; exact inside
    have word : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x2085bf := by
      rw [stack]
      refine (mt.mem.load (n := 64) inside).trans ?_
      rw [call.mem]
      exact word64_at _ _ _
    have pcA : a.cpu.RIP = 0x2074ec := mt.pc.trans call.pc
    have src : a.cpu.GPR[7] = root u := (congrArg (·[7]) mt.regs).trans call.src
    have switch := PrepCleanup.richSwitch (k := j) (sig := sig) (i := u) (ret := 0x2085bf)
      (Trap.handler he) ha ba sa pcA src (back.tables.kept ka) area word (by decide)
    refine (switch.map (Q := RetryRich w e sig u) fun _ _ _ _ _ hit => Or.inr hit).bind ?_
    rintro l c sw
    have last := PrepCleanup.followRichMx (k := l) (sig := sig) he sw.ready sw.back sw.segments
      (SysTransition.restore_tail (x := view c) sw.pc) (trapMatchesSelf (view c))
    apply (last.map (Q := RetryRich w e sig u) fun _ _ _ _ _ hit => Or.inl hit).weaken
    rintro t d ⟨hd,bd,sd,kd,dd,cd,md,z,⟨zpc,zax,zkeep,zram⟩,mz'⟩
    have mz := mz'.ordinary
    have dz : d.cpu.GPR = z.regs := mz.regs
    have kept (r : Nat) (hr : r < 32) (away : r ∉ [0,1,2,4,6,7,15]) :
        d.cpu.GPR[r] = b.cpu.GPR[r] := by
      simp at away
      rw [dz,zkeep r hr (by simp; omega)]
      show c.cpu.GPR[r] = _
      rw [sw.keep r hr (by simp; omega)]
      show (view a).regs[r] = _
      rw [mt.regs]
      exact call.keep r hr (by simp; omega)
    have m3 : Frame Inputs a.cpu.external c.cpu.external := sw.frame
    have m4 : Frame Inputs (view c).ram (view d).ram := by
      rw [← zram]
      exact mz.mem
    have frame : Frame (RetryOutside idle) (view b).ram (view d).ram :=
      (outA.trans (m3.mono fun _ hp => hp.1)).trans (m4.mono fun _ hp => hp.1)
    have stackFrame : Frame (SysTransition.RetryStack (retrySp idle)) (view b).ram (view d).ram :=
      ((s1.trans (mt.mem.mono fun _ hp => SysTransition.RetryStack.input choice hp)).trans
        (m3.mono fun _ hp => SysTransition.RetryStack.input choice hp)).trans
        (m4.mono fun _ hp => SysTransition.RetryStack.input choice hp)
    refine ⟨⟨hd,bd,sd,da.trans (sw.data.trans dd),ca.trans (sw.caches.trans cd),
      fun sys => ((sw.system (sys.transfer ka.regs)).transfer kd.regs),
      fun no => absurd no (by decide),?_,mz.pc.trans zpc,?_,?_,?_,frame⟩,
      md.trans (sw.mxcsr.trans ma)⟩
    · apply h.after stackFrame
      intro r hr mem
      exact kept r hr (by simp at mem ⊢; omega)
    · rw [dz,zkeep 4 (by decide) (by decide)]
      show c.cpu.GPR[4] = _
      rw [sw.sp,stack]
      exact (Schedule.retrySp.top idle).symm
    · rw [dz,zax]
      show c.cpu.GPR[15] = _
      rw [sw.keep 15 (by decide) (by decide)]
      show (view a).regs[15] = _
      rw [mt.regs]
      exact call.result
    · show d.cpu.CR3 = root u
      exact kd.root.trans sw.selected

open Kernel.Proofs.Direct.SlotModel.SysTransition (Retry RetryControl AtRetryHandler procWord
  RetryBytes)
variable {a : PlatformState} {i : Fin 16} {sp : Addr}

theorem protectedRetryDispatchMxPlan (he : EnvValid c6iMetalLayout e) (ready : Ready w e a)
    (backed : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a) (h : Retry i sp (view a))
    (small : (procWord i a.cpu.external 14).toNat < 34) :
    ∃ m, Resume.PlanCost e sig (Registry.PC.protect (RetryControl w e sig)) (2+m) k a
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        Kept a c ∧ DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        AtRetryHandler i sp (view a) (view c) ∧
        Frame (RetryAway sp) a.cpu.external c.cpu.external) := by
  have stable : ∀ p, RetryBytes p → Resume.StableByte w p :=
    fun _ hp => Inputs.stable ready.world (SysTransition.RetryBytes.input hp)
  have first := protectFollowMx (k := k) (sig := sig) (Trap.handler he) ready backed seg stable
    (Registry.PC.RetryMx.Checked.SlotModel.SysTransition.Retry.guarded h) (.refl _)
  apply RunGuardCold.Cost.bindVariable first
  rintro j c ⟨rd,bc,sg,keep,data,cache,mx,y0,caller,mt0⟩
  have call := caller.actual mt0
  have nr : (SysTransition.number (view c)).toNat < 34 := by
    rw [call.nr]
    exact small
  obtain ⟨n,proof⟩ := Registry.PC.RetryMx.Checked.SlotModel.SysTransition.RetrySafe.ordinary
    call.toCaller nr
  have next := protectFollowMx (k := j) (sig := sig) (Trap.handler he) rd bc sg
    (fun _ hp => Inputs.stable rd.world (SysTransition.RetryBytes.input hp)) proof (.refl _)
  refine ⟨n,next.weaken ?_⟩
  rintro _ d ⟨rd',bc',sg',keep',data',cache',mx',y,hd,mt⟩
  have fr : Frame (fun p => ¬Window (sp-8).toNat 8 p) (view c).ram y.ram := by
    rw [hd.mem,SysTransition.pushed,call.spAt]
    refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ (fun _ hp lo hi => hp ⟨lo,hi⟩)
    rcases call.stackAddr with rfl | rfl <;> decide
  have away : Frame (RetryAway sp) a.cpu.external d.cpu.external := by
    refine (call.frame.mono ?_).trans ((fr.mono ?_).trans (mt.mem.mono fun _ hp => hp.1))
    · intro q hp
      refine ⟨hp.1,?_⟩
      have out := hp.2
      rcases call.stackAddr with rfl | rfl <;> unfold Window at * <;>
        simp only [BitVec.reduceSub,BitVec.reduceToNat] at * <;> omega
    · intro q hp
      have out := hp.2
      unfold Window at *
      omega
  exact ⟨rd',bc',sg',keep.trans keep',data.trans data',cache.trans cache',mx'.trans mx,
    call.handlerAt hd mt,away⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
