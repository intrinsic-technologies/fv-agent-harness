import Kernel.Proofs.ProcessLaunchFrames
import Kernel.Proofs.ProcessLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def FirstImages : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k →
    Images w (traceWith e sig b k).cpu.external

def FirstWindows : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k →
    ∀ i : ProcessView.Slot, i.val < 3 →
      ProcessView.InitialWindow (traceWith e sig b k).cpu.external i (ProcessView.image w i)

def FirstLoaded : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k →
    ∀ i : ProcessView.Slot, i.val < 3 →
      ProcessView.Loaded (traceWith e sig b k).cpu.external i (ProcessView.image w i)

end Kernel.Proofs.Direct.ProcessLaunch
