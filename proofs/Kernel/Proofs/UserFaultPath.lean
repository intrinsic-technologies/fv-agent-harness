import Kernel.Proofs.UserFaultHandoff
import Kernel.Proofs.UserRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.UserRun (AtUser AtTrap DataFields TableFrame at_prefix)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.TrapLanding (UserStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l cut : Nat} {a b c d : PlatformState} {t : BusCpu} {i : Fin 16}
  {v : Int} {hv : Hardware v}

structure ProcEntry (i : Fin 16) (v : Int) (hv : Hardware v) (k : Nat) (b c : PlatformState)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (l : Nat) (d : PlatformState) :
    Prop where
  call : FaultExit w e sig l i v hv c d
  fields : DataFields d.cpu
  tables : TableFrame b d
  records : Frame FaultDispatch.records b.cpu.external d.cpu.external
  kernel : Span e sig (UserStep w e sig) (k+1) c l d

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
