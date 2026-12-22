import Harness.Proofs.ProcessResultsEditSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

def observation (site : ResultIO.Failure) (code : Int) : ResultIO.Observation :=
  if code < 0 then .failed site code else .changed

def ChmodRejected : Prop :=
  ∀ {s t f a}, Entry s f a → a.tool = .chmod → Workspace.mode a.value = none →
    AtReply s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009) →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a .badMode)

def ChmodReturned : Prop :=
  ∀ {r k e s t f a m}, Entry s f a → a.tool = .chmod → Workspace.mode a.value = some m →
    Returned r k e (.chmod (Workspace.work a.first) m) s t 0x1f97 a →
    Resident t.external 0x100030210 (ToolsArgs.outputs a).value →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a (observation .chmod (e.code r)))

def RenameReturned : Prop :=
  ∀ {r k e s t f a dst}, Entry s f a → a.tool = .rename → a.second = some dst →
    Returned r k e (.rename (Workspace.work a.first) (Workspace.work dst)) s t 0x19e6 a →
    Resident t.external 0x100040220 (ToolsArgs.outputs a).second →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a (observation .rename (e.code r)))

end JobChannel.HTTPS.Agent.ProcessResults.Edit
