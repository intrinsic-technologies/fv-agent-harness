import Harness.Proofs.Guarantees.HttpRouteRead
import Harness.Proofs.Guarantees.ReplyHistoryJoined
import Harness.Proofs.HighLinesTrace
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Kernel.Spec.PacketFilter
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup (pcAt)
open Harness.Proofs.ReplyHistory (Joined)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def parserJournal (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : HighLines.Journal where
  ready := fun _ _ => True
  keep := fun _ _ => trivial
  span n m bs := ∃ ds, ReadSpan r (k+n) (k+m) ds ∧ Joined r (k+n) (k+m) bs ds ∧
    PostCalls r (k+n) (k+m)
  visit n z s := ∃ peer, JournalSession (k+n) r k n t cfg z peer s
  cut n := ∃ ds, ReadSpan r (k+n) t ds ∧ PostCalls r (k+n) t
  dest := JournalTarget
  localPC := by
    intro i lo hi
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      intro eq
      unfold pcAt at eq
      have same := congrArg (fun x : BitVec 64 => (x - JobChannel.Startup.entry).toNat) eq
      simp only [BitVec.add_comm JobChannel.Startup.entry,BitVec.add_sub_cancel,
        BitVec.toNat_ofNat] at same
      omega
  refill := by decide
  join := by
    intro i j l xs ys left right ok
    obtain ⟨a,readA,matchA,callA⟩ := left
    obtain ⟨b,readB,matchB,callB⟩ := right
    exact ⟨a ++ b,readA.join readB,matchA.join matchB ok,callA.append callB⟩
  extend := by
    intro i j xs left right
    obtain ⟨a,readA,_,callA⟩ := left
    obtain ⟨b,readB,callB⟩ := right
    exact ⟨a ++ b,readA.join readB,callA.append callB⟩

end Harness.Proofs.ServiceObservable.HttpRoute
