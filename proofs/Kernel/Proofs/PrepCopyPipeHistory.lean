import Kernel.Proofs.PrepCopyPipeTrace

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {p : Fin 16} {m r : Ram} {s : TraceStates} {k l : Nat} {owner : FsRun.Owners}

structure HistoryEdge (p : Fin 16) (b c : PlatformState) : Prop where
  rows : FixedRows p b.cpu.external c.cpu.external
  skip : b.cpu.RIP ≠ lm.execCloexecPc

end Kernel.Proofs.Direct.PrepCopy.Pipe
