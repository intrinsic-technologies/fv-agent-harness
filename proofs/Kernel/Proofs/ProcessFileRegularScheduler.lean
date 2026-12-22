import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessOutScheduleRelation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessOutside (ScheduleAt)
open ProcessOutside.ScheduleProof (RowRelation ScheduleLaw SchedulerOf ChoiceCutOf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {P : Ram → Prop}

theorem schedulerRules (scan : ScanFrame P) (wake : WakeFrame P) :
    RowRelation (Carries P) where
  refl := fun _ _ old => old
  trans := fun _ _ first second old => second (first old)
  scan := fun hw step => scan ((step.frame hw).mono fun _ hp => .inr hp)
  wake := fun _ step => wake step.outside

structure Continuations (P : Ram → Prop) : Prop where
  answer : AfterAnswer P
  park : AfterPark P
  fresh : AfterFresh P
  exit : AfterExit P
  fault : AfterFault P

private theorem finish {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {j m l : Nat} {i : Fin 16}
    (schedule : SchedulerOf (Carries P) UserTarget)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (stop : ScheduleAt w e sig b j i m x) (actual : traceWith e sig b m = x)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (lo : j < m) (hi : m ≤ l) : P x.cpu.external → P (traceWith e sig b l).cpu.external := by
  have keep := schedule ent stop actual cov lo hi
    (fun r mr => next.away r (Nat.lt_of_lt_of_le lo mr)) next.user
  unfold Carries at keep
  rw [actual] at keep
  exact keep

theorem continuations (schedule : SchedulerOf (Carries P) UserTarget) : Continuations P := by
  constructor
  · intro w e sig b j i r m x l ent ready
    exact finish schedule ent (.answer ⟨r,ready⟩) ready.actual
  · intro w e sig b j i m x l ent parked
    exact finish schedule ent (.park parked) parked.scan.actual
  · intro w e sig b j i m x l ent fresh
    obtain ⟨_,_,_,entry,_,path,_⟩ := fresh.history
    exact finish schedule ent (.fresh fresh) (path.traced entry.atIndex entry.covered).2.1
  · intro w e sig b j i m x l ent scan ready
    exact finish schedule ent (.exit scan ready) scan.actual
  intro w e sig b j i n m x l ent scan decision
  exact finish schedule ent (.fault scan decision) scan.actual

theorem scheduleRows (law : ScheduleLaw (Carries P) UserTarget)
    (scan : ScanFrame P) (wake : WakeFrame P)
    (read : RetryRow P 0) (write : RetryRow P 1)
    (readv : RetryRow P 2) (writev : RetryRow P 3)
    (wait : RetryRow P 24) (poll : RetryRow P 30)
    (choice : ChoiceCutOf (Carries P) UserTarget) : Continuations P :=
  continuations (law (schedulerRules scan wake) read write readv writev wait poll choice)

end Kernel.Proofs.Direct.ProcessFiles.Regular
