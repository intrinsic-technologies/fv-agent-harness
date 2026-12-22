import Kernel.Proofs.ProcessOutSchedule
import Kernel.Proofs.ProcessSwitchPeerLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot stateWord RoundEntry)
open SlotModel.SysTransition (procWord)
open SlotModel.FaultDispatch (RestorePoint)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false
set_option maxRecDepth 8192

def RetryCut (nr : Addr) : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a t},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    procWord (roundSlot first n) x.cpu.external 14 = nr →
    CoveredPrefix e sig b t → j ≤ t →
    Between (traceWith e sig b) j t ∨
      ∃ m l y, j < l ∧ l < t ∧ Between (traceWith e sig b) j l ∧
        ParkReturn w e sig b u ret idle flag nr j a m l y

def RestartCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k t : Nat) : Prop :=
  Between (traceWith e sig b) k t ∨
    ∃ d y, k < d ∧ d < t ∧ Between (traceWith e sig b) k d ∧
      WaitingScan w e sig b d y none 0x2071d0 ∧ RoundEntry 0x2071d0 (view y)

def Away (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k t : Nat) : Prop :=
  ∀ r, k ≤ r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3

structure RejectCuts : Prop where
  ordinary : ∀ {w e sig b i ret k x t},
    ParkLanding w e sig b i ret k x → InvalidReply i x →
    CoveredPrefix e sig b t → k ≤ t → Away e sig b k t → RestartCut w e sig b k t
  fault : ∀ {w e sig b m z i ret k x t},
    RestorePoint w e sig b m z i ret k x → WaitingScan w e sig b m z none ret →
    (ret = 0x20749b ∨ ret = 0x2071d0) → stateWord z.cpu.external i = 1 →
    InvalidReply i x → CoveredPrefix e sig b t → k ≤ t →
    Away e sig b k t → RestartCut w e sig b k t

def ChoiceCut : Prop :=
  ∀ {w e sig b u ret k x i t}, ParkFacts w e sig b u ret false k x →
    stateWord x.cpu.external i = 1 → ParkChoice i ret (view x) →
    CoveredPrefix e sig b t → k ≤ t → Away e sig b k t → RestartCut w e sig b k t

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
