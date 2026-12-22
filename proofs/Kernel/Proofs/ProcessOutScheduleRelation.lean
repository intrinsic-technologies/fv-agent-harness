import Kernel.Proofs.ProcessOutScheduleCuts
import Kernel.Proofs.ScheduleRunParkAdvanceTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot stateWord RoundEntry)
open SlotModel.SysTransition (procWord)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev Relation := TraceStates → Nat → Nat → Prop
abbrev Target := TraceStates → Nat → Prop

structure RowRelation (R : Relation) : Prop where
  refl : ∀ s k, R s k k
  trans : ∀ {s i j k}, i ≤ j → j ≤ k → R s i j → R s j k → R s i k
  scan : ∀ {w e sig b u k}, valid w →
    ParkScanTick w e sig u k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    R (traceWith e sig b) k (k+1)
  wake : ∀ {w e sig b v k}, valid w →
    ParkWakeTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    R (traceWith e sig b) k (k+1)

def RetryCutOf (R : Relation) (T : Target) (nr : Addr) : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a t},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    procWord (roundSlot first n) x.cpu.external 14 = nr →
    CoveredPrefix e sig b t → j ≤ t → T (traceWith e sig b) t →
    R (traceWith e sig b) j t ∨
      ∃ m l y, j < l ∧ l < t ∧ R (traceWith e sig b) j l ∧
        ParkReturn w e sig b u ret idle flag nr j a m l y

def RestartCutOf (R : Relation) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k t : Nat) : Prop :=
  R (traceWith e sig b) k t ∨
    ∃ d y, k < d ∧ d < t ∧ R (traceWith e sig b) k d ∧
      WaitingScan w e sig b d y none 0x2071d0 ∧ RoundEntry 0x2071d0 (view y)

def ChoiceCutOf (R : Relation) (T : Target) : Prop :=
  ∀ {w e sig b u ret k x i t}, ParkFacts w e sig b u ret false k x →
    stateWord x.cpu.external i = 1 → ParkChoice i ret (view x) →
    CoveredPrefix e sig b t → k ≤ t → Away e sig b k t → T (traceWith e sig b) t →
    RestartCutOf R w e sig b k t

def SchedulerOf (R : Relation) (T : Target) : Prop :=
  ∀ {w e sig b j i l x t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    ScheduleAt w e sig b j i l x → traceWith e sig b l = x →
    CoveredPrefix e sig b t → j < l → l ≤ t → Away e sig b l t →
    T (traceWith e sig b) t → R (traceWith e sig b) l t

def ScheduleLaw (R : Relation) (T : Target) : Prop :=
  RowRelation R → RetryCutOf R T 0 → RetryCutOf R T 1 →
    RetryCutOf R T 2 → RetryCutOf R T 3 → RetryCutOf R T 24 → RetryCutOf R T 30 →
    ChoiceCutOf R T → SchedulerOf R T

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
