import Kernel.Proofs.NanoTimeReply
import Kernel.Proofs.SysTransitionTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (lm field Roles)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c : PlatformState} {u : Fin 16} {ip : Addr} {t : BusCpu}
variable {i j k n h : Nat}

structure Resources (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (k : Nat) (m : Ram) : Prop where
  base : ClockBase e sig model k m
  layout : UserMap.LayoutWords m
  dma : FlowCert.DmaBacked m

structure Start (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (j k : Nat) (u : Fin 16) (ip : Addr) : Prop where
  call : SysTransition.IssuedAt w e (traceWith e sig model) j u ip
  number : regRax (traceWith e sig model j).cpu = 32
  env : EnvValid c6iMetalLayout e
  data : Resources e sig model k (traceWith e sig model (j+1)).cpu.external
  covered : CoveredPrefix e sig model (j+1)
  index : (traceWith e sig model (j+1)).stepNum = j+1
  clock : (traceWith e sig model (j+1)).tsc = e.clock.sample (j+1)

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
