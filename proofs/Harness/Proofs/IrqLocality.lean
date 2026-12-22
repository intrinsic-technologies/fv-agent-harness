import Harness.Proofs.IrqPending
import Harness.Proofs.IrqCoreMonitor
import Harness.Proofs.IrqCsRefresh
import Harness.Proofs.IrqNextIPStep
import Harness.Proofs.IrqCoreRF
import Harness.Proofs.IrqOracleTimeline

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open JobChannel.HTTPS.Agent.Device
open IrqTransport IrqOracle
open scoped X86.Machine.Hardware
variable {L : LayoutConfig} {e : PlatformEnv} {s t : PlatformState}
  {r : JobChannel.HTTPS.Agent.KernelRun} {start : Nat} {c : IrqClock r start}

def clearPending (s : PlatformState) : PlatformState := IrqTransport.pending (.No_Event,0) s

def sampledInput (s t : PlatformState) : PlatformState :=
  let b := clearPending s
  {b with cpu := {b.cpu with external := t.cpu.external, traceEventsRev := t.cpu.traceEventsRev, oracle := t.cpu.oracle}}

def fetchInput (s t : PlatformState) : PlatformState :=
  monitorInput (monitorState t.cpu) (sampledInput s t)

def cacheInput (s t : PlatformState) :=
  let b := fetchInput s t
  {b with cpu := {b.cpu with CS := t.cpu.CS}}

def FetchMatches (s t : PlatformState) : Prop :=
  (fetchInput s t).cpu = (clearPending t).cpu ∨
    (ReadyToStepCore (clearResumeFlag (cacheInput s t).cpu) ∧
      (s.cpu.CS = t.cpu.CS ∨ CsInput (fetchInput s t) (cacheInput s t)) ∧
      {beforeFetch (clearResumeFlag (cacheInput s t).cpu) with Next_IP := t.cpu.Next_IP} =
        beforeFetch (clearResumeFlag (clearPending t).cpu))

end JobChannel.HTTPS.Agent.Low.Irq
