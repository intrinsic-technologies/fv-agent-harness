import Harness.Proofs.ProcessResultsEditLocalSpec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

def GuardedTail : Prop :=
  ∀ {s : CPU} {src : Word} {xs bs : Bytes},
    Binary.Site ToolsEffects.body1b4c s 0x1c22 → PartialReply s xs →
    ToolsShared.Room s → gpr s 3 = 0x10000c000 → gpr s 6 = src →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    Resident s.external src (bs ++ [0]) → 0 ∉ bs →
    0 < xs.length → xs.length < 16384 → xs.length + bs.length ≤ 16384 →
    ∃ t, ProcessTools.Path ProcessTools.OffGate s t ∧ Output s t (true, xs ++ bs)

def GuardedReject : Prop :=
  ∀ {s t f a}, Entry s f a → a.tool = .chmod → Workspace.mode a.value = none →
    AtReply s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009) →
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Output s u (ResultIO.formatted a .badMode)

def GuardedChmod : Prop :=
  ∀ {r k e s t f a m}, Entry s f a → a.tool = .chmod → Workspace.mode a.value = some m →
    Returned r k e (.chmod (Workspace.work a.first) m) s t 0x1f97 a →
    Resident t.external 0x100030210 (ToolsArgs.outputs a).value →
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Output s u (ResultIO.formatted a (observation .chmod (e.code r)))

def GuardedRename : Prop :=
  ∀ {r k e s t f a dst}, Entry s f a → a.tool = .rename → a.second = some dst →
    Returned r k e (.rename (Workspace.work a.first) (Workspace.work dst)) s t 0x19e6 a →
    Resident t.external 0x100040220 (ToolsArgs.outputs a).second →
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Output s u (ResultIO.formatted a (observation .rename (e.code r)))

end JobChannel.HTTPS.Agent.ProcessResults.Edit
