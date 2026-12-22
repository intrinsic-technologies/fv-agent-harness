import Harness.Proofs.ProcessResultsStatFailureSpec
import Harness.Proofs.ProcessResultsStatSpec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness (literal)

def GuardedTail (pc : Nat) (d : Reg) : Prop :=
  ∀ {s : CPU} {name : String} {path : Bytes} {v : Word},
    Binary.Site ToolsEffects.body2000 s pc → PartialReply s [] →
    ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Message (gpr s 7) (literal name) → gpr s d = v →
    Resident s.external 0x10002c0d0 (path ++ [0]) → 0 ∉ path → path.length ≤ 299 →
    ∃ t, ProcessTools.Path ProcessTools.OffGate s t ∧ Output s t (false, ResultIO.failure name path v.toInt)

def GuardedAt207a := GuardedTail 0x207a 0
def GuardedAt207d := GuardedTail 0x207d 6

def GuardedFormat : Prop :=
  ∀ {r k} {a : _root_.JobChannel.Harness.Tools.Action} {e s t f},
    a.tool = .stat → Entry s f a → Returned r k a e s t →
    ∃ u o, ProcessTools.Path ProcessTools.OffGate t u ∧
      ResultIO.Invoke r k a [e] o ∧ Output s u (ResultIO.formatted a o)

end JobChannel.HTTPS.Agent.ProcessResults.Stat
