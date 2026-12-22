import Kernel.Proofs.AssemblySliceCostInvalid
import Kernel.Proofs.ProcessRunReleaseTicks
import Kernel.Proofs.UserFaultOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr lm)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources CleanupStep ControlledCleanup followSelected)
open Assembly.Slice (CheckedTick)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (AtCleanup releaseCost)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j l : Nat}
  {model x y b c : PlatformState} {i s : Fin 16} {v : Int} {hv : Hardware v}
  {a ret : Addr} {z : View}

structure ReleaseVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (s i : Fin 16) (a ret : Addr) (k : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  steps : Span e sig (CleanupStep w e sig) k b j c
  bound : k + releaseCost (view b) i a ≤ j
  entry : AtCleanup w e s i a ret b c
  current : ramReadU32 c.cpu.external lm.currentSlotAddr = s.val.toUInt32

end Kernel.Proofs.Direct.SlotModel
