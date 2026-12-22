import Kernel.Proofs.BlockedOriginBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

def NoRegularWrite (s : TraceStates) (i : Slot) (j : Nat) : Prop :=
  nr s j ∈ [1,3] → ¬ ∃ (f : Fin 32) (o : Fin 128),
    (s j).cpu.GPR[7] = bump f.val ∧ slotNumber (s j).cpu.external i f = o.val + 1 ∧
      ofKind (s j).cpu.external o.val = 1

def SleepersG (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (d : Nat) (x : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ i, BlockedIO x i → ∃ j ip, j < d ∧ Away s i j d ∧
    SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x ∧ NoRegularWrite s i j

def UserHistoryG : Prop :=
  ∀ {w e sig b d}, Booted pin w e b → CoveredPrefix e sig b d →
    (traceWith e sig b d).cpu.CPL = 3 → SleepersG w e sig b d (traceWith e sig b d)

def FreshG (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (v : Slot) (j : Nat) (y : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ i, BlockedIO y i →
    (i = v ∧ ∃ ip, SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 y ∧
      NoRegularWrite s i j) ∨
    (i ≠ v ∧ Frame (IssueBytes i) (s j).cpu.external y.cpu.external)

def FramesG (x y : PlatformState) : Prop :=
  ∀ i, BlockedIO y i → Frame (IssueBytes i) x.cpu.external y.cpu.external

def CallbackG (R : TraceStates → Nat → Nat → Prop) : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a l},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    SleepersG w e sig b d x → ParkPrefix first n x.cpu.external →
    t ≤ l → CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    ∃ m r y, t < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m r y ∧ R (traceWith e sig b) t r

def ChoiceG (R : TraceStates → Nat → Nat → Prop) : Prop :=
  ∀ {w e sig b u ret k x v l}, ParkFacts w e sig b u ret false k x →
    ParkChoice v ret (view x) → stateWord x.cpu.external v = 1 →
    k ≤ l → (∀ r, k ≤ r → r < l → (traceWith e sig b r).cpu.CPL ≠ 3) →
    CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    (R (traceWith e sig b) k l ∧ FramesG x (traceWith e sig b l)) ∨
    ∃ d y, k < d ∧ d ≤ l ∧ Approach w e sig b d y ∧
      R (traceWith e sig b) k d ∧ FramesG x y

def ScheduleG (R : TraceStates → Nat → Nat → Prop) : Prop :=
  ∀ {w e sig b k x l}, CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    Approach w e sig b k x → SleepersG w e sig b k x → k ≤ l →
    (∀ r, k ≤ r → r < l → (traceWith e sig b r).cpu.CPL ≠ 3) →
    R (traceWith e sig b) k l ∧ SleepersG w e sig b l (traceWith e sig b l)

end Kernel.Proofs.Direct.PipeRetry
