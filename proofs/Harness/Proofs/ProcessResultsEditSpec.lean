import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessResultsDeny

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

structure AtReply (s t : CPU) (pc : Nat) : Prop extends SavedSlots s t where
  ready : ReadyToStep t
  ip : t.RIP = pcAt pc
  buf : PartialReply t []

structure Returned (r : KernelRun) (k : Nat) (e : ResultIO.Event) (op : Workspace.Op)
    (s t : CPU) (pc : Nat) (a : Tools.Action) : Prop extends AtReply s t pc where
  file : ResultIO.FileCall r k e op
  code : (gpr t 0).toInt = e.code r
  first : Resident t.external 0x10002c0d0 (ToolsArgs.outputs a).first

def ChmodPrefix (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s}, Session r k n i f a live → a.tool = .chmod →
    live [] j s → Entry s f a →
    match Workspace.mode a.value with
    | none => ∃ l t, j ≤ l ∧ live [] l t ∧
        AtReply s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009)
    | some m => ∃ e l t, j ≤ l ∧ live [e] l t ∧
        Returned r k e (.chmod (Workspace.work a.first) m) s t 0x1f97 a ∧
        Resident t.external 0x100030210 (ToolsArgs.outputs a).value

def RenamePrefix (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s}, Session r k n i f a live → a.tool = .rename →
    live [] j s → Entry s f a →
    ∃ dst e l t, a.second = some dst ∧ j ≤ l ∧ live [e] l t ∧
      Returned r k e (.rename (Workspace.work a.first) (Workspace.work dst)) s t 0x19e6 a ∧
      Resident t.external 0x100040220 (ToolsArgs.outputs a).second

def Commands (r : KernelRun) (k n : Nat) : Prop :=
  Command r k n .chmod ∧ Command r k n .rename

end JobChannel.HTTPS.Agent.ProcessResults.Edit
