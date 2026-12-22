import Kernel.Proofs.RegistryTransfer
import Kernel.Proofs.FsRunHistory

namespace Kernel.Proofs.Registry

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct Direct.RunSecurity KernelObjects.FdPipe
set_option autoImplicit false

variable {s : TraceStates} {owner : FsRun.Owners} {k : Nat}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {o r : StepObs} {I : Invariant}

theorem ChannelFrame.after (h : ChannelFrame s k)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3)
    (skip : (s k).cpu.CPL = 0 → (s k).cpu.RIP ≠ FsRun.lm.execCloexecPc)
    (pre : FsRun.Channels s k owner) : FsRun.Channels s (k+1) owner :=
  pre.frame_after seen skip h.same h.live (fun i _ => h.original i)

end Kernel.Proofs.Registry
