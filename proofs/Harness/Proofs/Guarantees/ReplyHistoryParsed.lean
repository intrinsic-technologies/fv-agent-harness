import Harness.Proofs.Guarantees.ReplyHistoryJoined
import Harness.Proofs.Guarantees.AuthorizeQuiet
import Harness.Proofs.ServiceHttpMachine

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine
open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open ServiceObservable (JournalQuiet)

structure Parsed (r : KernelRun) (x : TlsExchange) (d : Nat) (raw : Bytes) : Prop where
  post : serviceArrival r d ServiceSite.postResume = true
  single : ∀ j, x.tick ≤ j → j < d → serviceArrival r j ServiceSite.post = false
  status : dword (r.state (d+1)).cpu 0 = 0 ↔ raw = []
  parse : ∃ i j parser, x.tick ≤ i ∧ j ≤ d ∧ Joined r i j parser x.reads.reverse ∧
    Http.Cpu.AllBlocksUsed parser ∧ raw = Http.response parser ∧ JournalQuiet r j (d+1)

end Harness.Proofs.ReplyHistory
