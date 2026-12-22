import Kernel.Proofs.AssemblyExecSource
import Kernel.Proofs.AssemblyExecValidateCut
import Kernel.Proofs.LoaderBoundaryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
open SlotModel.HighCert (ExecTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

open Kernel.Proofs.KernelObjects.ElfLoader (negEnoexec elfSrcSize)
variable {m : Ram} {y : View}

def PreDecision (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (u : View) :
    Resume.Post := fun _ c =>
  Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
    ((∃ z v, Direct.Matches z (view c) ∧ AtRefusal u.regs v z ∧
        v ≠ KernelObjects.Dispatch.kBlock ∧ Frame PreKept (execStack u.regs u.ram) z.ram) ∨
      Ready i u.regs (view c).ram (view c) ∧
      (∃ n, InodeSource (view c).ram n ∧ n ≠ 2) ∧
      Frame PreKept (execStack u.regs u.ram) (view c).ram)

def PreCheck (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k a c o => ExecTick w e sig k a c o ∨
      (i ≠ 0 ∧ Assembly.Slice.SlotTameK i SlotModel.HighCert.physKeep w e sig k a c o)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
