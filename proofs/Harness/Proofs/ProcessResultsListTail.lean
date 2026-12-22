import Harness.Proofs.ProcessResultsListPaths
import Harness.Proofs.ResultErrorSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce body1e7f)
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

def Denied : Prop :=
  ∀ {s : CPU} {path : Bytes},
    Binary.Site body1e7f s 0x1ec2 → ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Accum s [] → ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, ErrorReturn s t 0x2085 (ResultIO.failure "open" path (gpr s 14).toInt)

def Failed : Prop :=
  ∀ {s : CPU} {xs path : Bytes},
    Binary.Site body19ce s 0x1af0 → ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Accum s xs → ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, ErrorReturn s t 0x1aff (xs ++ ResultIO.failure "getdents64" path (gpr s 12).toInt)

def Closed : Prop :=
  ∀ {s : CPU} {xs : Bytes} {ok : Bool},
    Binary.Site body19ce s 0x1b19 → ToolsShared.Room s → StackRoom s →
    gpr s 5 = stackPtr s + 0xc0 →
    memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64 = (if ok then 1 else 0) →
    (if ok then Accum s xs else Assembled s xs) →
    ∃ t, Route s t ∧ Output s t (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
