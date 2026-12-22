import Harness.Proofs.ServiceWallTimeBody
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def WallTimeThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Secure.Point s 0xf8e 7 [stackTop s] → stackTop s = pcAt 0x1362 →
    gpr s 7 = 0 → stackPtr s = 0x103fef928 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ u reading, Boundary r l u ∧ Secure.Wall.Result (physicalEnv r k t) s u reading ∧
        SameTransport s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
