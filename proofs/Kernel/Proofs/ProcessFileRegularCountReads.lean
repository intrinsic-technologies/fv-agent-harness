import Kernel.Proofs.ProcessFileRegularCountPark
import Kernel.Proofs.ProcessFileRegularReadvRow
import Kernel.Proofs.ProcessOutScheduleReadPlan
import Kernel.Proofs.ProcessOutScheduleReadRetry
import Kernel.Proofs.ProcessOutsideRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open ProcessOutside.ScheduleProof
open RunGuardCold (ParkReturn)
open RunGuardCold.Fresh (readvFreshEntry finishAt readvEndAt)
open SlotModel.SysTransition
open SlotModel.Schedule (roundSlot)
open SlotModel.VectorIO (readvLowFrame readvHighFrame readvPreserved readvEffects
  readvRetryReturn area_highV)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

private theorem readSpan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {j l : Nat} {i : Fin 16} {C : Prop}
    (path : Span e sig (Read.Tick w e sig C i) j a l c)
    (low : Frame ReadKeptLow a.cpu.external c.cpu.external) :
    both a.cpu.external → both c.cpu.external := by
  have high : Frame Read.Fields a.cpu.external c.cpu.external :=
    path.fold (fun _ y => Frame Read.Fields a.cpu.external y.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans s.2.2.1
  apply stableBoth
  intro p hp
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · exact high p (.inl (.inr ⟨inode.1,by omega⟩))
  · exact high p (.inr (.inr ⟨k,row⟩))
  · unfold Window at cwd
    exact low p ⟨by omega,by omega⟩
  unfold Window at state
  exact low p ⟨by omega,by omega⟩

theorem retryReadBoth : RetryRow both 0 := by
  intro w e sig b u ret idle first n flag k x j a t h nr _ le user
  have st := retrySp_cases idle
  obtain ⟨ready,call,stk,ctx,fs,arg⟩ := SlotModel.SysTransition.ParkHandler.readEntry h nr
  obtain ⟨m,pos,plan⟩ := Read.scalarPlan (C := roundSlot first n ≠ 0) (sig := sig) (j := j)
    h.facts.boot.2.1 ready h.facts.segments id call stk ctx fs arg (by decide) (parkCode h.facts)
  obtain ⟨l,c,elapsed,hi,path,atC,res,kc⟩ :=
    ProcessSwitch.byUser plan (fun s => s.2.1) h.facts.actual h.facts.covered le user
  have low := readLowFrame st res
  have carry : Carries both (traceWith e sig b) j l := by
    unfold Carries
    rw [h.facts.actual,atC]
    exact readSpan path low
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact .inl carry
  have high := readHighFrame st res
  have rich := Read.park h path
  have secure := Read.secureSpan path
  refine .inr ⟨m,l,c,by omega,lt,carry,?_⟩
  exact ParkReturn.ofEffects h.facts (rich.map fun _ _ _ _ _ hit => hit.tick) elapsed
    (readRetryReturn st h.facts.back res) (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior)
    (ParkRich.mxcsr rich) (fun v _ => SlotModel.SysTransition.readPreserved low high v)
    (fun v => .inl (readState low v))
    (readEffects h.facts st secure res)
    (readOrigin h.facts res kc fun p hp => high p (area_high hp))

theorem retryReadvBoth : RetryRow both 2 := by
  intro w e sig b u ret idle first n flag k x j a t h nr _ le user
  have st := retrySp_cases idle
  obtain ⟨ready,call,env,fs,pool⟩ := SlotModel.VectorIO.ParkHandler.readvEntry h nr
  obtain ⟨m,pos,plan⟩ := Read.vectorPlan (C := roundSlot first n ≠ 0) (sig := sig) (j := j)
    h.facts.boot.2.1 call env id ready h.facts.segments fs pool (parkCode h.facts)
  obtain ⟨l,c,elapsed,hi,path,atC,res,kc⟩ :=
    ProcessSwitch.byUser plan (fun s => s.2.1) h.facts.actual h.facts.covered le user
  have low := readvLowFrame st res
  have carry : Carries both (traceWith e sig b) j l := by
    unfold Carries
    rw [h.facts.actual,atC]
    exact readSpan path low
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact .inl carry
  have high := readvHighFrame st res
  have rich := Read.park h path
  have secure := Read.secureSpan path
  refine .inr ⟨m,l,c,by omega,lt,carry,?_⟩
  exact ParkReturn.ofEffects h.facts (rich.map fun _ _ _ _ _ hit => hit.tick) elapsed
    (readvRetryReturn st h.facts.back (SlotModel.VectorIO.TrapResult.done res))
    (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior) (ParkRich.mxcsr rich)
    (fun v _ => readvPreserved low high v) (fun v => .inl (readState low v))
    (readvEffects h.facts st secure res)
    (readOrigin h.facts res kc fun p hp => high p (area_highV hp))

theorem readvBoth (scalar : ScalarRow both) (blocked : BlockedRow both) :
    CallRow both (fun nr => nr = 2) := by
  intro w e sig b j i n ip l ent call nr cov next old
  obtain ⟨k,h,front,le,a,dispatch,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    KeyHandoff.before_user (arrival ent call nr (by decide)) rfl call.covered
      (fun s => s.2.1) next.order next.user
  have atK := (front.traced rfl call.covered).2.1
  have lo := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ before _ _ => Nat.le.step before)
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  obtain ⟨ready,seg,cr,env,fs,pool,_,code⟩ :=
    readvFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := Read.vectorPlan (C := i ≠ 0) (sig := sig) (j := k)
    call.env cr env id ready seg fs pool code
  obtain ⟨t,c,len,hi,path,atC,res,cc⟩ :=
    ProcessSwitch.byUser plan (fun s => s.2.1) atK (cov.mono le) le next.user
  subst c
  obtain ⟨ticks,secure,mx⟩ := Read.freshSpan b rd.world hm (kp.root.trans src.selected.root) path
  have rp := finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (readvEndAt kc ticks secure mx res cc)
  have low : Frame ReadKeptLow h.cpu.external (traceWith e sig b t).cpu.external := by
    apply (SlotModel.VectorIO.readvKeptFrame res).mono
    rintro p ⟨bot,top⟩
    exact ⟨FsRun.Records.input ⟨bot,by omega⟩,.inl (by simp only [BitVec.reduceToNat]; omega),
      by omega,by unfold Window; omega,.inl top⟩
  have final := readSpan path low (replyBoth before old)
  by_cases park : (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock
  · have two : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq nr
    exact blocked ent call cov next hi rp
      (by rw [two]; unfold Assembly.Slice.RetryNumber; decide) park (by omega) final
  exact scalar ent call cov next hi rp park (by omega) final

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
