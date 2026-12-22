import Harness.Proofs.Guarantees.OnlineHistorySpec

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n : Nat} {key : Bytes} {P : Nat → Slot.CPU → Prop}

private theorem fromHeader
    (read : Header r k n key P) (post : HttpRoute.Post r k n key P)
    (deliver : Reply r k n key P)
    {i : Nat} {root s : Slot.CPU} {loop : Main.Loop}
    (bound : i ≤ n) (live : P i s)
    (supplies : Code.Supplies root) (loaded : Decode.Loaded root.external)
    (head : Code.Header root s (some key) loop) (empty : Code.Prefix .requestHead s [])
    (history : Turns r k key (tlsAttempts r k i) (Pipes.taken r k i .request) loop) :
    Path r k key (tlsAttempts r k n) := by
  rcases Nat.eq_or_lt_of_le bound with rfl | before
  · exact .between history
  rcases read before live supplies loaded head empty with quiet |
      ⟨m, caller, u, q, later, _, atPost, invoked, nonempty, charge, taken, journal⟩
  · rw [quiet]
    exact .between history
  obtain ⟨l, x, le, hi, recorded, tick, body, calls, outcome⟩ :=
    post supplies loaded invoked atPost journal
  have admitted : Admitted r k (Pipes.taken r k i .request) loop q x := by
    refine ⟨?_, body.symm, ?_, ?_⟩
    · rw [tick, Nat.add_sub_cancel_left, taken]
      exact List.prefix_rfl
    · rw [body]
      exact nonempty
    · rw [body]
      exact charge
  have current : Path r k key (tlsAttempts r k l) := by
    rw [recorded]
    exact .pending history admitted calls
  rcases Nat.eq_or_lt_of_le hi with rfl | active
  · exact current
  rcases outcome with done | ⟨v, atReply, response, valid, stayed⟩
  · exact (Nat.ne_of_lt active done).elim
  rcases deliver active atReply supplies loaded response valid with quiet |
      ⟨j, w, returned, limit, atHead, ok, next, fresh, same, trace⟩
  · rw [quiet]
    exact current
  let answer := History.reply Decode.fn (History.check loop.history q).1
    (Http.response x.reads.reverse)
  have more := Turns.advance (next := answer.1) (body := answer.2)
    history admitted calls rfl ok
  rw [body] at more
  apply fromHeader read post deliver limit atHead supplies loaded next fresh
  rw [trace, recorded, same, stayed, taken]
  exact more
termination_by n-i
decreasing_by omega

theorem path (start : Boot r k n key P) (read : Header r k n key P)
    (post : HttpRoute.Post r k n key P) (deliver : Reply r k n key P) :
    Path r k key (tlsAttempts r k n) := by
  rcases start with quiet | ⟨i, root, s, began, limit, live, supplies, loaded, head, empty, taken, journal⟩
  · rw [quiet]
    exact .between (.initial 0)
  apply fromHeader read post deliver limit live supplies loaded head empty
  rw [taken, journal]
  exact .initial began

theorem keyedPath : Composition := by
  intro stages run ed pinned start length first covered lib token enabled
  obtain ⟨_, boot, read, post, reply⟩ :=
    stages run ed pinned start length first covered lib token enabled
  exact path boot read post reply

end Harness.Proofs.ServiceObservable.OnlineHistory
