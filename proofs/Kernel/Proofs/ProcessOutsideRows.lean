import Kernel.Proofs.ProcessOutside
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly.Slice NetRun.DenialVisit RunGuardCold ProcessFiles
open SlotModel.SysTransition (IssuedCall AtSchedule)
set_option autoImplicit false
set_option maxRecDepth 8192

def Between (s : TraceStates) (j l : Nat) : Prop :=
  Update (s j).cpu.external (s l).cpu.external

inductive ScheduleAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (l : Nat) (x : PlatformState) : Prop
  | answer : AnswerStop w e sig b j i l x → ScheduleAt w e sig b j i l x
  | park : ParkedCaller w e sig b i l x → ScheduleAt w e sig b j i l x
  | fresh : ExecFreshReady w e sig b i l x → ScheduleAt w e sig b j i l x
  | exit : WaitingScan w e sig b l x none 0x2070b2 → AtSchedule (view x) →
      ScheduleAt w e sig b j i l x
  | fault {n : Nat} : WaitingScan w e sig b l x none 0x20749b →
      FaultDecision w e sig b j (traceWith e sig b j) (traceWith e sig b (j+1)) i n l x →
      ScheduleAt w e sig b j i l x

def Cut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (t : Nat) : Prop :=
  let s := traceWith e sig b
  Between s (j+1) t ∨ ∃ l x, j < l ∧ l ≤ t ∧ s l = x ∧
    Between s (j+1) l ∧ ScheduleAt w e sig b j i l x

def Row (accept : Nat → Prop) : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → accept (regRax (traceWith e sig b j).cpu).toNat →
    CoveredPrefix e sig b t → j < t → Cut w e sig b j i t

def TrapRow : Prop :=
  ∀ {w e sig b j i t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    UserRun.AtTrap w sig (j+1) i (traceWith e sig b (j+1)) →
    CoveredPrefix e sig b t → j < t → Cut w e sig b j i t

def Scheduler : Prop :=
  ∀ {w e sig b j i l x t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    ScheduleAt w e sig b j i l x → traceWith e sig b l = x →
    CoveredPrefix e sig b t → j < l → l ≤ t →
    (∀ r, l ≤ r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3) →
    Between (traceWith e sig b) l t

end Kernel.Proofs.Direct.ProcessOutside
