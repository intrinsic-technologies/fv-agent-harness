import Kernel.Proofs.ProcessOutScheduleRelation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open SlotModel.FaultDispatch (RestorePoint)
open ProcessSwitch (InvalidReply)
open Assembly.Slice (PeerStatus)
set_option autoImplicit false
set_option maxRecDepth 8192

def TableLaw (R : Relation) : Prop :=
  ∀ {s : TraceStates} {k : Nat},
    Frame FsRun.TableBytes (s k).cpu.external (s (k+1)).cpu.external → R s k (k+1)

structure RejectCutsOf (R : Relation) (T : Target) : Prop where
  ordinary : ∀ {w e sig b i ret k x t},
    ParkLanding w e sig b i ret k x → InvalidReply i x →
    CoveredPrefix e sig b t → k ≤ t → Away e sig b k t → T (traceWith e sig b) t →
    RestartCutOf R w e sig b k t
  fault : ∀ {w e sig b m z i ret k x t},
    RestorePoint w e sig b m z i ret k x → WaitingScan w e sig b m z none ret →
    (ret = 0x20749b ∨ ret = 0x2071d0) → stateWord z.cpu.external i = 1 →
    InvalidReply i x → CoveredPrefix e sig b t → k ≤ t → Away e sig b k t →
    T (traceWith e sig b) t → RestartCutOf R w e sig b k t

def Landing (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState) : Prop :=
  ParkLanding w e sig b i ret k x ∨
    ∃ m z, RestorePoint w e sig b m z i ret k x ∧ WaitingScan w e sig b m z none ret ∧
      (ret = 0x20749b ∨ ret = 0x2071d0) ∧ stateWord z.cpu.external i = 1 ∧
      stateWord x.cpu.external i = 1 ∧ PeerStatus x.cpu.external i

def InstallCutOf (R : Relation) : Prop :=
  ∀ {w e sig b u ret k x i t}, ParkFacts w e sig b u ret false k x →
    stateWord x.cpu.external i = 1 → ParkChoice i ret (view x) → k ≤ t →
    R (traceWith e sig b) k t ∨
      ∃ l y, k < l ∧ l < t ∧ R (traceWith e sig b) k l ∧ Landing w e sig b i ret l y

def ChoiceLaw (R : Relation) (T : Target) : Prop :=
  RowRelation R → TableLaw R → RejectCutsOf R T → ChoiceCutOf R T

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
