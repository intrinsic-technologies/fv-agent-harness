import Kernel.Proofs.ConsoleRunStaging
import Kernel.Proofs.EntryRestoreRepTiming
import Kernel.Proofs.LiveCertificateReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open EntryRestore
open EntryRestore.Rep.Wipe (Timing)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat}
variable {o r : StepObs} {p q : Prop}

structure HandoffStep (e : PlatformEnv) (sig : SignalSchedule) (i : Nat)
    (a c : PlatformState) (o : StepObs) : Prop where
  edge : Edge e sig i a c o
  quiet : CpuNicQuiet o
  uart : o.uartWrites = []
  ring : c.cpu.CPL = 0
  retired : ∃ m, retiredMemory e (raiseSignal (sig i) a) = some m ∧
    Frame a.nic.cfg.writable a.cpu.external m

end Kernel.Proofs.Direct.KeyHandoff
