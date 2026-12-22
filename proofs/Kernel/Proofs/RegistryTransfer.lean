import Kernel.Proofs.RegistryChannels
import Kernel.Proofs.FsRunFrame
import Kernel.Proofs.RegistryFileTables

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct Direct.RunSecurity KernelObjects.FdPipe
set_option autoImplicit false

variable {s : TraceStates} {owner : FsRun.Owners} {k : Nat}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {i : Fin 16} {t : BusCpu} {I : Invariant}

theorem ChannelFrame.same (h : ChannelFrame s k) :
    FsRun.SameChannels (s k).cpu.external (s (k+1)).cpu.external :=
  ⟨fun i f => (h.fd i f).symm,fun j => (h.refs j).symm,fun j => (h.kind j).symm,
    fun j => (h.obj j).symm,fun p => (h.pipe p).symm⟩

theorem ChannelFrame.channels (h : ChannelFrame s k) (user : (s k).cpu.CPL = 3)
    (pre : FsRun.Channels s k owner) : FsRun.Channels s (k+1) owner :=
  pre.frame user h.same h.live (fun i _ => h.original i)

end Kernel.Proofs.Registry
