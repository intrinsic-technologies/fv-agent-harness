import Kernel.Proofs.ProcessOutSchedulePositions
import Kernel.Proofs.ProcessOutReleaseLive
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord RoundEntry)
open SlotModel.FaultDispatch (RestorePoint)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false

def PositionSpan (s : TraceStates) (k d : Nat) : Prop :=
  ∀ a, k ≤ a → a < d → Frame PositionBytes (s a).cpu.external (s (a+1)).cpu.external

def Rescan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (k : Nat) (x : PlatformState) (t : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ d y, k < d ∧ d < t ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
    RoundEntry 0x2071d0 (view y) ∧
    (∀ v, stateWord y.cpu.external v = 2 →
      Frame (ProcessSwitch.IssueBytes v) x.cpu.external y.cpu.external) ∧
    ∃ l j, k ≤ l ∧ l ≤ j ∧ j ≤ d ∧ PositionSpan s k l ∧
      SlotModel.ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l (s l) j (s j) ∧
      Release.Along s l j ∧ PositionSpan s j d

structure RejectByUser : Prop where
  ordinary : ∀ {w e sig b i ret k x t},
    ParkLanding w e sig b i ret k x → InvalidReply i x →
    CoveredPrefix e sig b t → k ≤ t → Away e sig b k t → (traceWith e sig b t).cpu.CPL = 3 →
    Rescan w e sig b i k x t
  fault : ∀ {w e sig b m z i ret k x t},
    RestorePoint w e sig b m z i ret k x → WaitingScan w e sig b m z none ret →
    (ret = 0x20749b ∨ ret = 0x2071d0) → stateWord z.cpu.external i = 1 →
    InvalidReply i x → CoveredPrefix e sig b t → k ≤ t → Away e sig b k t →
    (traceWith e sig b t).cpu.CPL = 3 → Rescan w e sig b i k x t

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
