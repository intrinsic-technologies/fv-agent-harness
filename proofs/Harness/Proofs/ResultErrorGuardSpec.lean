import Harness.Proofs.ResultErrorSpec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

def GuardedErrorCall : Prop :=
  ∀ {s a : CPU} {ret : Nat} {xs path : Bytes} {name : String} {v : Word},
    ToolsTrace.Pushed s a 0x2270 (pcAt ret) →
    (pcAt ret).toNat < memoryLimit Mem →
    ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Accum s xs →
    Message (gpr s 7) (literal name) → gpr s 6 = v →
    ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, ErrorReturn s t ret (xs ++ ResultIO.failure name path v.toInt) ∧
      ProcessTools.Path ProcessTools.OffGate a t

end JobChannel.HTTPS.Agent.ProcessResults
