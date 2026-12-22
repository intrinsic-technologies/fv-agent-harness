import Harness.Proofs.ProcessResultsRunSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

def Pump (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s t row first fork shut}, Session r k n i f a live → a.tool = .run →
    Entry s f a → live [first,fork,shut] j t → Parent a s t 0x1c78 →
    Opened r k row first fork shut → (gpr t 14).toInt = fork.code r →
    memLoad t.external (gpr t 5 + (-48#64)) 32 = 2 →
    ∃ (reads : List ResultIO.Event) (close : ResultIO.Event) (all : Bytes) (eof : Bool) (u : CPU),
      j ≤ close.resume ∧ live (first :: fork :: shut :: (reads ++ [close])) close.resume u ∧
      Parent a s u 0x1d10 ∧ Capture.Window r k n row first fork shut reads close ∧
      ResultIO.Drain r row reads all eof ∧ (gpr u 14).toInt = fork.code r ∧
      (gpr u 3).toNat = (all.take ResultIO.captureLimit).length ∧
      Resident u.external 0x100042350 (all.take ResultIO.captureLimit)

end JobChannel.HTTPS.Agent.ProcessResults.Run
