import Kernel.Proofs.ProcessFilePoolScheduler
import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessOutVectorFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall raxCell rax_field stateCell state_field procWord)
open ProcessOutside.ScheduleProof (SchedulerOf)
open RunGuardCold.Fresh (Replied RepliedW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l t : Nat} {i : Fin 16} {ip : Addr}

private theorem parked (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (p : RunGuardCold.Blocked.Ready w e sig b i j l (traceWith e sig b l))
    (jl : j < l) (le : l ≤ t) (cov : CoveredPrefix e sig b t)
    (part : Interval (traceWith e sig b) j t) :
    Keeps (traceWith e sig b) l t := by
  have run : memLoad (traceWith e sig b l).cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have np : procWord i (traceWith e sig b l).cpu.external 14 ≠ 6 := by
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have nr : memLoad (traceWith e sig b l).cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    exact np
  have plan := Kernel.Proofs.OutsidePark.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.blockPlan
    (sig := sig) (l := l) p.boot.2.1 p.selected p.reply p.ret run p.block nr
  obtain ⟨m,d,path,bound,_,elapsed,sel,kept,data,out⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl (cov.mono le)
      (fun hit => hit.raw.kernel.priv.1) le part.user
  obtain ⟨_,actual,ticks⟩ := path.traced rfl (cov.mono le)
  have raw := path.map (Q := RunGuardCold.Blocked.Tick w e sig) fun _ _ _ _ _ hit => hit.raw
  have mx : d.cpu.MXCSR = (traceWith e sig b l).cpu.MXCSR :=
    raw.fold (fun _ z => z.cpu.MXCSR = (traceWith e sig b l).cpu.MXCSR) rfl
      fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have park := RunGuardCold.Blocked.scanBlocked p.waitingScan raw sel kept data mx out
    p.runnable p.saved p.retry
  have pre : Keeps (traceWith e sig b) l m := by
    apply keepsOfFrames
    intro k lo hi q hq
    have hit := ticks k lo hi
    rcases hq with inode | ⟨o,row⟩ | fd
    · unfold Window at inode
      exact hit.words q (.inr ⟨by omega,by omega⟩)
    · unfold Window at row
      have := o.isLt
      exact hit.raw.files q (.inr ⟨by omega,by omega⟩)
    exact hit.raw.files q (.inl ⟨1,fd⟩)
  intro fd o inode held
  exact pre.trans (fromScheduled occ schedule ent (.park park) actual cov (by omega) bound
    (fun r lo hi => part.quiet r (by omega) hi) part.user
    (fun r lo hi => part.live r (by omega) hi)) (by omega) held

theorem wideResponse (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedW w e sig b j i ip l (traceWith e sig b l))
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (long : j+1+1 ≤ l) (le : l ≤ t) (cov : CoveredPrefix e sig b t)
    (part : Interval (traceWith e sig b) j t) : Keeps (traceWith e sig b) l t := by
  intro fd o inode held
  by_cases block : (view (traceWith e sig b l)).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
    exact parked occ schedule ent
      (rp.blocked ent.here ent.src chk call (cost := 1) (by decide) long eligible block)
      (by omega) le cov part held
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst t
    exact keepsOfFrames (i := l) (j := l) (fun _ lo hi => False.elim (by omega)) held
  exact afterReply wideAnswer (answerSchedule occ schedule) ent call rp block long cov
    ⟨lt,part.user,fun r lo hi => part.quiet r (by omega) hi,
      fun r lo hi => part.live r (by omega) hi⟩ held

theorem retryResponse (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l (traceWith e sig b l))
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (long : j+1+1 ≤ l) (le : l ≤ t) (cov : CoveredPrefix e sig b t)
    (part : Interval (traceWith e sig b) j t) : Keeps (traceWith e sig b) l t := by
  intro fd o inode held
  exact wideResponse occ schedule ent call (ProcessOutside.widenWrite ent call rp)
    eligible long le cov part held

end Kernel.Proofs.Direct.ProcessFilePool
