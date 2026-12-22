import Kernel.Proofs.ProcessFilePoolSpec
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.AssemblyRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (AnswerStop)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192

structure Interval (s : TraceStates) (i j : Nat) : Prop where
  order : i < j
  user : (s j).cpu.CPL = 3
  quiet : ∀ l, i < l → l < j → (s l).cpu.CPL ≠ 3
  live : ∀ l, i ≤ l → l ≤ j → Transport.live link (s l) 1

def Keeps (s : TraceStates) (i j : Nat) : Prop :=
  ∀ {fd o u}, Files.File (s i) 1 fd o u → Holds s i j fd o u

def WhileLive (s : TraceStates) (i j : Nat) : Prop :=
  (∀ r, i ≤ r → r ≤ j → Transport.live ProcessView.link (s r) 1) → Keeps s i j

def OpenReply : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {h t j : Nat}, Booted pin w e b → Kernel.Spec.Execution.CoveredPrefix e sig b j →
    let s := Kernel.Spec.Execution.traceWith e sig b
    Interval s t j → Call pin s 1 h → (s h).cpu.GPR[0] = 4 →
    Files.Applied s h t → (s t).cpu.GPR[0].toInt ≥ 0 → Keeps s t j

def Visits : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i j : Nat}, Booted pin w e b → Kernel.Spec.Execution.CoveredPrefix e sig b j →
    let s := Kernel.Spec.Execution.traceWith e sig b
    Interval s i j → (s i).cpu.CPL = 3 →
    (Call pin s 1 i → nr s i ∉ [5,23,25,28,29]) → Keeps s i j

def AnswerSchedule : Prop :=
  ∀ {w e sig b h v l x j}, PhysicalEntry LiveQueueVisits w e sig b h v →
    AnswerStop w e sig b h v l x → traceWith e sig b l = x →
    CoveredPrefix e sig b j → h < l → l ≤ j →
    let s := traceWith e sig b
    (∀ r, l ≤ r → r < j → (s r).cpu.CPL ≠ 3) →
    (s j).cpu.CPL = 3 →
    (∀ r, l ≤ r → r ≤ j → Transport.live ProcessView.link (s r) 1) → Keeps s l j

def Row (number : Nat → Prop) : Prop :=
  ∀ {w e sig b i v n ip j}, PhysicalEntry LiveQueueVisits w e sig b i v →
    IssuedCall w e sig b i v n ip →
    let s := traceWith e sig b
    number (ProcessView.nr s i) → CoveredPrefix e sig b j → Interval s i j →
    (v = 1 → ProcessView.nr s i ∉ [5,23,25,28,29]) → Keeps s (i+1) j

def FaultRow : Prop :=
  ∀ {w e sig b i v j}, PhysicalEntry LiveQueueVisits w e sig b i v →
    UserRun.AtTrap w sig (i+1) v (traceWith e sig b (i+1)) →
    CoveredPrefix e sig b j → Interval (traceWith e sig b) i j → Keeps (traceWith e sig b) (i+1) j

end Kernel.Proofs.Direct.ProcessFilePool
