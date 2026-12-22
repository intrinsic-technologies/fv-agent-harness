import Harness.Proofs.ProcessResultsEntry
import Harness.Proofs.ProcessResultsAssembly
import Harness.Proofs.ProcessResultsEmit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t main : CPU} {f : Frame} {a : Tools.Action}
variable {r : KernelRun} {k n i j : Nat} {live : Live}

structure Commands (r : KernelRun) (k n : Nat) : Prop where
  read : Command r k n .readFile
  write : Command r k n .writeFile
  list : Command r k n .listDir
  stat : Command r k n .stat
  chmod : Command r k n .chmod
  rename : Command r k n .rename
  run : Command r k n .run

theorem Commands.get (h : Commands r k n) (tool : Tool) : Command r k n tool := by
  cases tool with
  | readFile => exact h.read
  | writeFile => exact h.write
  | listDir => exact h.list
  | stat => exact h.stat
  | chmod => exact h.chmod
  | rename => exact h.rename
  | run => exact h.run

end JobChannel.HTTPS.Agent.ProcessResults
