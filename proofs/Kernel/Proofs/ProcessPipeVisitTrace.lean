import Kernel.Proofs.ProcessPipeVisitThrough
import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.BlockedOriginBound
import Kernel.Proofs.ScheduleRunParkDispatchCut
import Kernel.Proofs.BlockedOriginAdvanceSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution RunGuardCold PipeRetry ProcessSwitch
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

def ReturnedWithHistory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option Slot) (ret : Addr) (idle flag : Bool) (i : Slot)
    (number : Addr) (l : Nat) (a : PlatformState) (t : Nat) : Prop :=
  ∃ m r y, 0 < m ∧ l < r ∧ r ≤ t ∧ ParkReturn w e sig b u ret idle flag number l a m r y ∧
    BodyHistory e sig b i number l a r y

def CallbackAtTransfer : Prop :=
  ∀ {w e sig b u ret idle first n flag d x l a k t p wr xs L},
    ParkHandler w e sig b u ret idle first n flag d x l a →
    let i := roundSlot first n
    Sleepers w e sig b d x → ParkPrefix first n x.cpu.external →
    ParkDispatchCut w e sig i (retrySp idle) d x l a →
    Inside e sig b l t → FirstUser (traceWith e sig b) k → CoveredPrefix e sig b L →
    t < L → Commit (traceWith e sig b) k t p wr xs →
    AttributedThrough (traceWith e sig b) k t p wr xs L ∨
      ReturnedWithHistory w e sig b u ret idle flag i (procWord i x.cpu.external 14) l a t

def OtherCallbacks : Prop :=
  ∀ {w e sig b u ret idle first n flag d x l a t p},
    ParkHandler w e sig b u ret idle first n flag d x l a →
    let i := roundSlot first n
    let number := procWord i x.cpu.external 14
    let s := Checked.Execution.traceWith e sig b
    number = 24 ∨ number = 30 → l ≤ t → Rings.count s (t+1) p ≠ Rings.count s t p →
    ReturnedWithHistory w e sig b u ret idle flag i number l a t

def ApproachThrough : Prop :=
  ∀ {w e sig b d x k t p wr xs l}, Approach w e sig b d x → Sleepers w e sig b d x →
    Inside e sig b d t → FirstUser (traceWith e sig b) k → CoveredPrefix e sig b l →
    t < l → Commit (traceWith e sig b) k t p wr xs →
    AttributedThrough (traceWith e sig b) k t p wr xs l

end Kernel.Proofs.Direct.ProcessPipeVisit
