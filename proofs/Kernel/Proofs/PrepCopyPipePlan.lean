import Kernel.Proofs.KernelTables.RuntimeFdTables
import Kernel.Proofs.PrepCopyPipeTrace
import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel (Ready KernelState DataKept KernelChecked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c : PlatformState} {p : Fin 16} {m r : Ram} {Q : View → Prop}

structure Arrived [NetworkConfig] (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (p : Fin 16)
    (Q : View → Prop) (c : PlatformState) : Prop where
  ready : Ready w e c
  state : KernelState c
  kept : SlotModel.Kept b c
  data : DataKept b c
  result : ∃ y, Q y ∧ Matches y (view c)
  rows : FixedRows p b.cpu.external c.cpu.external
  tables : FdTables b.cpu.external → FdTables c.cpu.external

end Kernel.Proofs.Direct.PrepCopy.Pipe
