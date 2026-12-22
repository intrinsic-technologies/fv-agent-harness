import Harness.Proofs.Guarantees.WorkListSpec
import Harness.Proofs.ProcessResultsCommand

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.WorkList

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open JobChannel.HTTPS.Agent.ProcessResults (Past Resume)
open ResultIO (FileCall)

structure Service (r : KernelRun) (k n : Nat) : Prop where
  opening : ∀ {i f} {a : Tools.Action} {e : ResultIO.Event} {s t}, a.tool = Tool.listDir →
    Past r k e.issue i f [] → ToolIO.Accepted r k e.issue i f a →
    Resume r k n e s t 0x1a42 → gpr s 0 = 4 → gpr s 7 = 0x10002c0d0 →
    gpr s 6 = 0 → gpr s 2 = 0 → Resident s.external 0x10002c0d0 (Harness.Spec.ToolsArgs.outputs a).first →
    FileCall r k e (.openFile 2 (Workspace.work a.first) {} 0) ∧
      (0 ≤ e.code r → e.code r = 2)
  listing : ∀ {i f} {a : Tools.Action} {e : ResultIO.Event} {s t first prev}, a.tool = Tool.listDir →
    Past r k e.issue i f (first :: prev) → ToolIO.Accepted r k e.issue i f a →
    FileCall r k first (.openFile 2 (Workspace.work a.first) {} 0) → first.code r = 2 →
    (∀ x ∈ prev, FileCall r k x (.listDir 2)) →
    Resume r k n e s t 0x1a8a → gpr s 0 = 11 → gpr s 7 = 2 →
    gpr s 6 = 0x100040350 → gpr s 2 = 8192 →
    FileCall r k e (.listDir 2)
  close : ∀ {i f} {a : Tools.Action} {e : ResultIO.Event} {s t first prev}, a.tool = Tool.listDir →
    Past r k e.issue i f (first :: prev) → ToolIO.Accepted r k e.issue i f a →
    FileCall r k first (.openFile 2 (Workspace.work a.first) {} 0) → first.code r = 2 →
    (∀ x ∈ prev, FileCall r k x (.listDir 2)) →
    Resume r k n e s t 0x1b17 → gpr s 0 = 5 → gpr s 7 = 2 →
    FileCall r k e (.close 2)

end Harness.Proofs.ProcessWorkspace.WorkList
