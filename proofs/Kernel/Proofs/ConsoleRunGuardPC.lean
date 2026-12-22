import Kernel.Proofs.ConsoleRunAccessPC
import Kernel.Proofs.ConsoleRunBridge
import Kernel.Proofs.LoaderBoundaryDirectionReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Framed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i n : Nat} {b₀ b : PlatformState} {Q : View → Prop}

theorem Position.follow (h : Position w e sig b₀ i b) (he : EnvValid c6iMetalLayout e)
    (cert : LoaderBoundary.Direction.Guard n (view b) Q)
    (keep : ∀ y, Q y → Frame BusArea b.cpu.external y.ram) :
    PlanCost e sig (ReportStep dest w e sig b₀) n i b (Followed w e sig b₀ i b Q) :=
  followGuard h he cert.direction keep

console_schedule Position.build
console_schedule Leaf.prepare
console_schedule Leaf.finish
console_schedule Leaf.invoke
console_schedule Report.beginPlan
console_schedule Wait.beginCall
console_schedule Wait.samplePlan
console_schedule Wait.countdownPlan
console_schedule Wait.spinPlan
console_schedule Wait.runPlan
console_schedule Wait.invokePlan
console_schedule Wait.testRequestPlan
console_schedule Tx.Sending.put
console_schedule Tx.Sending.next
console_schedule Tx.Configured.start
console_schedule Tx.streamPlan
console_schedule Tx.setupOrExitPlan
console_schedule Tx.outputPlan
console_schedule Report.suffixPlan
console_schedule Report.Queried.transmit

end Kernel.Proofs.Direct.Console.Framed
