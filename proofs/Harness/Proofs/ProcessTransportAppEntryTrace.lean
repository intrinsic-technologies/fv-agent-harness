import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportAppEntrySpec
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open _root_.Harness.Proofs.Headline.Transport (Socket Reach)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TurnThrough : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Secure.Point s 0x12d6 7 [pcAt 0x1b00] → DataWritable s Secure.deadlineAddr 8 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ u value, Boundary r m u ∧ Secure.Turned (physicalEnv r k t) s u value ∧
        SameTransport s u ∧ CleanLow r i m

abbrev StartThroughHistory : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Main.bootKey r k ≠ none →
    Secure.Point s 0x1325 17 [pcAt 0x1af5] → gpr s 7 = Secure.accessAddr →
    Secure.StartAccess s → WritableRange s (stackPtr s - 72) 6 → stackPtr s = 0x103fef978 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ u, Boundary r m u ∧ Reach (AppWalk.config r k) z ∧ Handoff r k t s u ∧
        stackPtr u = 0x103fef930 ∧ (u.RIP = pcAt 0x1519 → ActiveSetup r k m) ∧
        (memLoad s.external Secure.startedAddr 8 ≠ 1 →
          memLoad u.external Secure.startedAddr 8 = 1 → ArenaBefore r k m) ∧
        (memLoad s.external Secure.startedAddr 8 ≠ 1 →
          memLoad u.external Secure.startedAddr 8 = 1 → PostHistory r k m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
