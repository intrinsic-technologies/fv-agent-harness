import Harness.Proofs.HighMainReadSpec
import Harness.Proofs.HighMainRejectJournalSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ReadJournal : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {root s : Slot.CPU} {loop : Main.Loop},
    Run r k t → k+n ≤ t → Boundary r (k+n) s →
    Code.Header root s (Main.bootKey r k) loop → Code.Prefix .requestHead s [] →
    (JournalQuiet r (k+n) t ∧ WritePrefix r k n (t-k) Code.Failure.bytes) ∨
      ∃ m u, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧ Stable s u ∧
        ∃ xs : Bytes, Code.Body root u (Main.bootKey r k) loop xs.length ∧ At u 0x4a88 ∧
          Resident u.external (Code.Port.requestData.base u) xs ∧ gpr u 13 = 1 ∧
          JournalQuiet r (k+n) (k+m) ∧ Pipes.sent r k m .reply = Pipes.sent r k n .reply ∧
          Pipes.taken r k m .request =
            Pipes.taken r k n .request ++ (_root_.JobChannel.Harness.Frame.request xs).bytes

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
