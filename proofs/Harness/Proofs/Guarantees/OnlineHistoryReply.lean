import Harness.Proofs.Guarantees.OnlineHistoryDriver
import Harness.Proofs.Guarantees.OnlineHistoryJournalSpec
import Harness.Proofs.HighMainReplySpec
import Harness.Proofs.HighMainRejectJournalSpec
import Harness.Proofs.HighMainStable
import Harness.Proofs.ProcessHighDeliverSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem physicalReply (walk : Ordinary) (preserve : TakenQuiet)
    (invoke : HighMain.ReplyCall) (result : HighMain.ReplyResult)
    (finish : HighMain.ReplyFinish) (deliver : History.Machine.HighDeliver)
    (write : HighMain.ReplyWriteJournal) (reject : HighMain.JournalRejected)
    (cleanup : HighMain.JournalCleanup) : PhysicalReply := by
  intro r k n key run enabled i root s loop raw _ live _ loaded response _
  obtain ⟨z, link, rest⟩ := live
  rw [← enabled] at response
  obtain ⟨a, start, call⟩ := invoke response
  obtain ⟨b, body, inside⟩ := deliver (call.site History.Machine.Delivery.found) call.args
    (call.loaded loaded) call.sentinel call.invoked.frame.bank.top
  obtain ⟨_, _, x, y, u, test, _, branch, _, tail, stable, outcome⟩ := result response call body
  have before := start.join (inside.join (.cons test (.cons branch tail)))
  have safe : JournalTarget u.RIP := by
    split at outcome
    · obtain ⟨_, _, here, _⟩ := outcome
      rw [here.ip]
      decide
    · rw [outcome.1.ip]
      decide
  rcases walk run link before safe with cut | ⟨l, il, atOutput, taken, same⟩
  · exact .inl cut
  have bound := atOutput.bound
  split at outcome
  · have quiet := (reject run bound atOutput.toBoundary outcome).1
    exact .inl ((quiet.same (by omega)).trans same)
  rename_i nonempty
  obtain ⟨here, out, ptr, len, size, data⟩ := outcome
  rcases write run bound atOutput.toBoundary out here ptr len size data nonempty with
      ⟨quiet, _⟩ | ⟨j, w, lj, hi, visit, kept, done, check, quiet, none, _, _⟩
  · exact .inl ((quiet.same (by omega)).trans same)
  have noInput := noRead preserve run atOutput (Nat.le_of_lt lj) (by omega) none
  have journal := (quiet.same (Nat.le_of_lt lj)).trans same
  obtain ⟨v, after, unchanged, next⟩ := finish done check
  have lastSafe : JournalTarget v.RIP := by
    split at next
    · rw [next.here.ip]
      decide
    · rw [next.2.top.ip]
      decide
  rcases walk run (resume atOutput hi visit) after lastSafe with cut |
      ⟨m, jm, endLink, held, silent⟩
  · exact .inl (cut.trans journal)
  have endBound := endLink.bound
  have last := silent.trans journal
  split at next
  · have quietEnd := (cleanup run endBound endLink.toBoundary next).1
    exact .inl ((quietEnd.same (by omega)).trans last)
  have head := next.1
  rw [enabled] at head
  exact .inr ⟨m, v, by omega, by omega,
    ⟨z, endLink, (stable.trans (kept.trans unchanged)).rest rest⟩,
    nonempty, head, next.2, held.trans (noInput.trans taken), last⟩

end Harness.Proofs.ServiceObservable.OnlineHistory
