import Kernel.Proofs.FamilyForkSave
import Kernel.Proofs.ProcessRunForkVisit
import Kernel.Proofs.KeyHandoffInteriorDispatch
import Kernel.Proofs.SlotModelHistoryAssembly
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (SaveCheck OutsideSave)
open Direct.LoaderBoundary (PidBound)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l : Nat}
  {s : TraceStates} {model b a d : PlatformState} {p : Fin 16} {ip : Addr}

structure ForkAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (l : Nat) (d : PlatformState) : Prop where
  state : traceWith e sig b l = d
  covered : CoveredPrefix e sig b l
  selected : Selected w e p d
  roles : Roles (traceWith e sig b) l
  entry : ForkEntry p (view d)
  conditions : UserRun.Conditions w sig l d
  frame : SysTransition.CallFrame p (traceWith e sig b j).cpu.external d.cpu.external
  dma : FlowCert.DmaBacked d.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
