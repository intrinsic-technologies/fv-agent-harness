import Kernel.Proofs.ProcessSwitchRetryOwner
import Kernel.Proofs.ProcessSwitchStepFp
import Kernel.Proofs.ProcessSwitchAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot owner)
open SlotModel.SysTransition (procWord slotWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {o : StepObs}
  {idle flag : Bool} {first n k j l m : Nat} {i v : Fin 16}
  {J : Addr → UInt8 → Prop} {P : Check}

theorem trapSwitchSimd (step : Schedule.TrapSwitchCheck w e sig u k x y o)
    (edge : Edge e sig k x y o) : Simd x y := by
  rcases step with t | sw
  · exact t.simd
  exact .ofVectorFp (sw.vectorFp edge)

private theorem sampleSimd {pc : Addr} {op : Form}
    (h : SlotModel.NetRun.Sampled w e sig pc op k x y o) : Simd x y := by
  have issue : SlotModel.HighCert.TrapWitness (fun _ => True) (fun _ _ => False)
      w e sig k x y o (view x) pc op :=
    ⟨h.ready,h.clear,.memory h.site (by
      intro q p v mem
      rw [h.none] at mem
      exact (List.not_mem_nil mem).elim),h.ip,.refl _,h.guard,h.bus⟩
  exact .ofVectorFp issue.vectorFp

private theorem pollSimd (step : SlotModel.SysTransition.PollEdgeX J w e sig k x y o) :
    Simd x y := by
  rcases step with code | code | ⟨phase,_⟩
  · exact code.control.1.simd
  · exact code.control.1.simd
  rcases phase with pause | ⟨_,test⟩
  · exact .ofVectorFp pause.vectorFp
  exact sampleSimd test

omit [Kernel.Proofs.NetworkConfig] in
theorem simdSpan (path : Span e sig P k x l y)
    (preserves : ∀ {j a c obs}, Edge e sig j a c obs → P j a c obs → Simd a c) : Simd x y :=
  path.fold (fun _ c => Simd x c) (.refl _) fun _ _ _ _ prev edge tick =>
    prev.trans (preserves edge tick)

theorem retryFpPlan (h : ParkHandler w e sig b u ret idle first n flag k x j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m j a (fun r y =>
      RetryOwner.WithOwner w e sig b u ret idle flag
        (procWord (roundSlot first n) x.cpu.external 14) j a m r y ∧ Simd a y) := by
  obtain ⟨_,saved⟩ := h.entry.saved
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with nr | nr | nr | nr | nr | nr <;> rw [nr]
  · obtain ⟨m,pos,plan⟩ := RetryOwner.SysTransition.readParkCaseTypedS0IO h nr
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,simdSpan path fun _ step => (SlotModel.SysTransition.CodeCheck.control step.1.1).1.simd⟩
  · obtain ⟨m,pos,plan⟩ := RetryOwner.SysTransition.writeParkCaseTypedS0IO h nr
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,simdSpan path fun _ step => (SlotModel.SysTransition.CodeCheck.control step.1.1).1.simd⟩
  · obtain ⟨m,pos,plan⟩ := RetryOwner.VectorIO.readvParkCaseS0IO h nr
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,simdSpan path fun _ step => (SlotModel.SysTransition.CodeCheck.control step.1.1).1.simd⟩
  · obtain ⟨m,pos,plan⟩ := RetryOwner.VectorIO.Writev.writevParkCaseS0IO h nr
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,simdSpan path fun _ step => (SlotModel.SysTransition.CodeCheck.control step.1.1).1.simd⟩
  · by_cases zero : roundSlot first n = 0
    · obtain ⟨m,pos,plan⟩ := RetryOwner.SysTransition.waitRetryZeroLogged h nr zero
      refine ⟨m,pos,plan.weaken ?_⟩
      rintro l y ⟨out,path⟩
      exact ⟨out,simdSpan path fun _ step => step.simd⟩
    obtain ⟨m,pos,plan⟩ := RetryOwner.SysTransition.waitParkCaseTypedSKeep h nr (.inl zero)
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,simdSpan path fun _ step => step.1.control.1.simd⟩
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ := RetryOwner.Borrow.Poll.pollStrongZeroXZR h nr zero nz
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.1.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,simdSpan path fun _ step => pollSimd step.2.drop⟩
  obtain ⟨m,pos,plan⟩ := RetryOwner.Borrow.Poll.pollStrongSlotSR h nr zero nz
  refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.1.1).weaken ?_⟩
  rintro l y ⟨path,_,out,_⟩
  exact ⟨out,simdSpan path fun _ step => pollSimd step.2.drop⟩

def FpHeld (i : Fin 16) (src x : PlatformState) : Prop :=
  (owner x.cpu.external = slotWord (some i) ∧ Simd src x) ∨
  (owner x.cpu.external ≠ slotWord (some i) ∧ SavedSimd i src x.cpu.external)

omit [Kernel.Proofs.NetworkConfig] in
theorem FpHeld.move (old : FpHeld i z x) (cpu : Simd x y)
    (eq : owner y.cpu.external = owner x.cpu.external)
    (fr : Frame (FxState.Save.region i) x.cpu.external y.cpu.external) :
    FpHeld i z y := by
  rcases old with ⟨on,sim⟩ | ⟨off,saved⟩
  · exact .inl ⟨eq.trans on,sim.trans cpu⟩
  exact .inr ⟨fun bad => off (eq.symm.trans bad),saved.frame fr⟩

theorem FpHeld.retry (old : FpHeld i z x)
    (p : ParkEntry w e sig b u ret idle first n flag k x)
    (live : Transport.live ProcessRun.lm x i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t a m r y, k < t ∧ t < r ∧ r ≤ l ∧
      ParkHandler w e sig b u ret idle first n flag k x t a ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m r y ∧ FpHeld i z y := by
  obtain ⟨cost,pos,plan⟩ := p.handler
  obtain ⟨t,a,lower,upper,_,_,_,h⟩ := byUser plan (fun s => s.1.kernel)
    p.facts.actual p.facts.covered le user
  obtain ⟨m,len,body⟩ := retryFpPlan h
  obtain ⟨r,y,lo,hi,_,_,⟨out,ow⟩,sim⟩ := byUser body (fun s => s.1.1.kernel)
    h.facts.actual h.facts.covered upper user
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have entry := simdSpan h.dispatch fun edge tick =>
    trapSwitchSimd (parkDispatchRoot tick).1.1.1 edge
  have st := (SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) i).mp live
  exact ⟨t,a,m,r,y,by omega,by omega,hi,h,out,old.move (entry.trans sim)
    (ow.trans (ParkOutside.ownerWord fr)) (retryPeerFrame h out st).image⟩

end Kernel.Proofs.Direct.ProcessSwitch
