import Kernel.Proofs.BlockedOriginBound
import Kernel.Proofs.ProcessSwitchAdvance
import Kernel.Proofs.ScheduleRunParkDispatchCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192

structure BodyHistory (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Slot) (number : Addr) (t : Nat) (a : PlatformState) (r : Nat) (y : PlatformState) :
    Prop where
  peer : ∀ v, v ≠ i → Frame (UserState.Reads v) a.cpu.external y.cpu.external
  blocked : number.toNat < 4 → number ≠ 2 → y.cpu.GPR[0] = kBlock →
    Frame (UserState.Reads i) a.cpu.external y.cpu.external
  commits : ∀ {k p wr v xs}, FirstUser (Execution.traceWith e sig b) k →
    t ≤ v → v < r → Commit (Execution.traceWith e sig b) k v p wr xs →
    owner p wr = i ∧ (number.toNat < 2 → y.cpu.GPR[0] ≠ kBlock)

def AdvanceCarries : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a m r y},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let number := procWord i x.cpu.external 14
    Sleepers w e sig b d x → ParkPrefix first n x.cpu.external →
    ParkDispatchCut w e sig i (retrySp idle) d x t a →
    ParkReturn w e sig b u ret idle flag number t a m r y →
    BodyHistory e sig b i number t a r y →
    ParkTraceCosted i w e sig (fun l z =>
      ParkFacts w e sig b u ret false l z ∧ ScanPlan w e sig b u ret l z ∧
        Sleepers w e sig b l z) r y

def SilentCarries : Prop :=
  ∀ {w e sig b l x d y}, Sleepers w e sig b l x → l ≤ d →
    (∀ r, l ≤ r → r < d → (traceWith e sig b r).cpu.CPL ≠ 3) →
    (∀ v, Transport.live ProcessRun.lm y v →
      Frame (IssueBytes v) x.cpu.external y.cpu.external ∧
      Frame (UserState.Reads v) x.cpu.external y.cpu.external) →
    (∀ r, l ≤ r → r < d → ∀ k p wr xs, FirstUser (Execution.traceWith e sig b) k →
      ¬ Commit (Execution.traceWith e sig b) k r p wr xs) →
    Sleepers w e sig b d y

end Kernel.Proofs.Direct.PipeRetry
