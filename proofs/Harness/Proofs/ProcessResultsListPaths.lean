import Harness.Proofs.ProcessResultsListSpec
import Harness.Proofs.ProcessResultsListRecords
import Harness.Proofs.ProcessResultsLibrary

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce body1e7f)
open Controller (word)
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

def Batch : Prop :=
  ∀ {s : CPU} {xs raw : Bytes} {names : List ResultIO.Entry},
    Binary.Site body19ce s 0x1abb → ToolsShared.Room s → Accum s xs →
    Records raw names → 0 < raw.length → raw.length ≤ 4096 →
    Resident s.external 0x100040350 raw →
    gpr s 3 = 0 → gpr s 12 = word raw.length →
    gpr s 13 = 0x10000c000 → gpr s 15 = 0x100040350 →
    ∃ t, Route s t ∧ Binary.Site body19ce t 0x1a70 ∧
        Accum t (xs ++ names.flatMap ResultIO.listEntry) ∧
        Changed s.external t.external (libraryWrites s) ∧ Keep s t [0,1,2,3,6,7,8,9,10,11]

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
