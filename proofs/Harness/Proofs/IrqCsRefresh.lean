import Harness.Proofs.IrqCsDecode
import Harness.Proofs.IrqCsReads
import Harness.Proofs.IrqCoreMasked
import Harness.Proofs.IrqPending

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq

open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions Harness.Spec.Runtime
open JobChannel.HTTPS.Agent.Low.IrqTransport (handleAsynchronousEvent_run_noEvent bus)
open _root_.JobChannel.HTTPS.Agent.Device
open scoped X86.Machine.Hardware

namespace CsRefresh

irq_cs_refresh_actions IrqTransport.deferAction, IrqTransport.ordinaryAction

end CsRefresh

structure CsInput (s t : PlatformState) : Prop where
  mask : CsMasked s.cpu.CS
  pe : s.cpu.CR0.extractLsb' 0 1 = 1#1
  lma : s.cpu.IA32_EFER.LMA = 1#1
  flat : FlatCode64 s.cpu.CS
  loaded : FlatCode64 (initializedCs s.cpu.CS)
  clear : s.cpu.Current_Event = .No_Event
  dst : t = {s with cpu := {s.cpu with CS := initializedCs s.cpu.CS}}

variable {L : LayoutConfig} {e : PlatformEnv} {s t : PlatformState}
  {a : RamState} {log : List Uart.Write}

end JobChannel.HTTPS.Agent.Low.Irq
