import Kernel.Proofs.ScheduleRunParkScanTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot scanTop retrySp RetryFrame RetryOutside stateWord)
open SlotModel.SysTransition (RestoreRoot RetryReturned procWord)
open SlotModel.FaultDispatch (RetryRestoredAt)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k j m l first n : Nat} {idle flag : Bool}

theorem parkRestoreTrace (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (backed : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (h : RetryFrame idle first n ret (view b))
    (pc : b.cpu.RIP = 0x20858a) (sp : b.cpu.GPR[4] = scanTop idle)
    (bit : b.cpu.GPR[15].setWidth 8 = setccSpec flag)
    (back : flag = true → RestoreRoot b.cpu.external u) :
    Resume.PlanCost e sig (ParkScanTick w e sig u) (if flag then 15 else 2) k b
      (fun _ c => RetryRestoredAt w e idle first n ret flag u b c ∧ c.cpu.MXCSR = b.cpu.MXCSR) := by
  have choice := SlotModel.Schedule.retrySp.choice idle
  cases flag with
  | false =>
    have bit0 : (view b).regs[15].setWidth 8 = 0 := bit.trans (by decide)
    have plan := ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler he) ready backed seg
      (fun _ hp => Inputs.stable ready.world (ScanLog.input hp))
      (ScanLog.Restore.restore_skip (x := view b) pc bit0) (.refl _)
    show Resume.PlanCost e sig _ 2 k b _
    apply (plan.map (Q := ParkScanTick w e sig u) fun _ _ _ _ _ hit => Or.inl hit).weaken
    rintro l c ⟨rc,bc,sc,keep,data,cache,mc,y,⟨ypc,yregs,yram⟩,mt⟩
    have regs : c.cpu.GPR = b.cpu.GPR := mt.regs.trans yregs
    have mem : Frame Inputs (view b).ram (view c).ram := by
      rw [← yram]
      exact mt.mem
    refine ⟨⟨rc,bc,sc,data,cache,fun sys => sys.transfer keep.regs,fun _ => keep,?_,
      mt.pc.trans ypc,by rw [regs]; exact sp,by rw [regs],
      by show c.cpu.CR3 = b.cpu.CR3; exact keep.root,mem.mono fun _ hp => hp.1⟩,mc⟩
    apply h.after (mem.mono fun _ hp => SlotModel.SysTransition.RetryStack.input choice hp)
    intro r _ _
    show c.cpu.GPR[r] = b.cpu.GPR[r]
    rw [regs]
  | true =>
    have back := back rfl
    have bit1 : (view b).regs[15].setWidth 8 = 1 := bit.trans (by decide)
    have plan := ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler he) ready backed seg
      (fun _ hp => Inputs.stable ready.world (ScanLog.input hp))
      (ScanLog.Restore.restore_cert (idle := idle) pc sp bit1 back) (.refl _)
    show Resume.PlanCost e sig _ (12 + (2 + 1)) k b _
    refine (plan.map (Q := ParkScanTick w e sig u) fun _ _ _ _ _ hit => Or.inl hit).bind ?_
    rintro j a ⟨ha,ba,sa,ka,da,ca,ma,y,call,mt⟩
    have m1 : Frame (RetryOutside idle) (view b).ram y.ram := by
      rw [call.mem]
      exact SlotModel.Schedule.retry_push_frame idle _ _
    have s1 : Frame (SlotModel.SysTransition.RetryStack (retrySp idle)) (view b).ram y.ram := by
      rw [call.mem]
      exact SlotModel.Schedule.retry_push_stack idle _ _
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
    have src : a.cpu.GPR[7] = Schedule.root u := (congrArg (·[7]) mt.regs).trans call.src
    have switch := parkSwitchTrace (k := j) (sig := sig) (i := u) (ret := 0x2085bf)
      (SlotModel.Trap.handler he) ha ba sa pcA src (back.tables.kept ka) area word (by decide)
    refine (switch.map (Q := ParkScanTick w e sig u) fun _ _ _ _ _ hit => Or.inr hit).bind ?_
    rintro l c sw
    have last := ScanLog.followTrap (k := l) (sig := sig) (SlotModel.Trap.handler he)
      sw.ready sw.back sw.segments (fun _ hp => Inputs.stable sw.ready.world (ScanLog.input hp))
      (ScanLog.Restore.restore_tail (x := view c) sw.pc) (.refl _)
    apply (last.map (Q := ParkScanTick w e sig u) fun _ _ _ _ _ hit => Or.inl hit).weaken
    rintro t d ⟨hd,bd,sd,kd,dd,cd,md,z,⟨zpc,zax,zkeep,zram⟩,mz⟩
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
    have stackFrame : Frame (SlotModel.SysTransition.RetryStack (retrySp idle)) (view b).ram (view d).ram :=
      ((s1.trans (mt.mem.mono fun _ hp => SlotModel.SysTransition.RetryStack.input choice hp)).trans
        (m3.mono fun _ hp => SlotModel.SysTransition.RetryStack.input choice hp)).trans
        (m4.mono fun _ hp => SlotModel.SysTransition.RetryStack.input choice hp)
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
      exact (SlotModel.Schedule.retrySp.top idle).symm
    · rw [dz,zax]
      show c.cpu.GPR[15] = _
      rw [sw.keep 15 (by decide) (by decide)]
      show (view a).regs[15] = _
      rw [mt.regs]
      exact call.result
    · show d.cpu.CR3 = Schedule.root u
      exact kd.root.trans sw.selected

theorem ParkHandler.restoreTrace (p : ParkHandler w e sig b u ret idle first n flag k x j a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y) :
    Resume.PlanCost e sig (ParkScanTick w e sig u) (if flag then 15 else 2) l y (fun t z =>
      Span e sig (ParkScanTick w e sig u) l y t z ∧ l + (if flag then 15 else 2) ≤ t ∧
      RetryRestoredAt w e idle first n ret flag u y z ∧
      ParkFacts w e sig b u ret false t z ∧ alive z ≤ alive x ∧
      NoRunBefore first n z.cpu.external ∧ stateWord z.cpu.external (roundSlot first n) = 2) := by
  have rr := out.returned
  have returned : RetryReturned (retrySp idle) (view x) (view y) :=
    p.atHandler.returned rr.pc rr.rsp rr.saves rr.stack
  have cursor : RetryFrame idle first n ret (view y) := by
    apply p.entry.cursor.after returned.stack
    intro r hr mem
    exact returned.keep r hr (by simp at mem ⊢; omega)
  have sp : y.cpu.GPR[4] = scanTop idle :=
    returned.rsp.trans (SlotModel.Schedule.retrySp.top idle).symm
  have r15 : y.cpu.GPR[15] = x.cpu.GPR[15] := returned.keep 15 (by decide) (by decide)
  have bit : y.cpu.GPR[15].setWidth 8 = setccSpec flag := by rw [r15]; exact p.entry.bit
  have h := out.facts
  have plan := parkRestoreTrace (k := l) (sig := sig) h.boot.2.1 rr.ready rr.back
    rr.segments cursor returned.pc sp bit (fun _ => h.root)
  apply plan.history.weaken
  rintro t z ⟨path,len,restored,mx⟩
  refine ⟨path,len,restored,?_,parkAfterBody prev p.entry.blocked p.outside out.state restored.frame⟩
  have log := path.map (Q := RootRich w e sig u) fun _ _ _ _ _ hit => ParkScanTick.root hit
  refine h.rootSpan log restored.ready restored.back restored.segments restored.data restored.caches
    (restored.system h.system) ?_ (restored.frame.mono fun _ hp => ParkOutside.retry idle hp)
    (by rw [mx]; exact id)
  rw [restored.cr3,h.cr3]
  cases flag <;> rfl

end Kernel.Proofs.Direct.RunGuardCold
