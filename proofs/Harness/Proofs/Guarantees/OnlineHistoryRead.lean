import Harness.Proofs.Guarantees.OnlineHistoryDriver
import Harness.Proofs.Guarantees.OnlineHistoryJournalSpec
import Harness.Proofs.HighMainReadJournalSpec
import Harness.Proofs.HighMainStable

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem physicalRead (reads : HighMain.ReadJournal) : PhysicalRead := by
  intro r k n key run enabled i root s loop before live head empty
  obtain ⟨z, link, rest⟩ := live
  rw [← enabled] at head
  rcases reads run link.bound link.toBoundary head empty with ⟨cut, _⟩ |
      ⟨j, u, later, bound, visit, stable, q, body, here, bytes, status, quiet, _, taken⟩
  · exact .inl (cut.same (Nat.le_of_lt before))
  rw [enabled] at body
  exact .inr ⟨j, u, q, later, by omega, ⟨z, resume link bound visit, stable.rest rest⟩,
    body, here, bytes, status, taken, quiet.same (Nat.le_of_lt later)⟩

theorem physicalGate (gate : GateAtCuts) : PhysicalGate := by
  intro r k n key run enabled j root s loop q before live supply body here bytes status
  rw [← enabled] at body
  rcases gate run before live supply body here bytes status with ⟨cut, _⟩ |
      ⟨m, caller, u, later, bound, ready, invoked, nonempty, charge, same, journal, _⟩
  · exact .inl cut
  rw [enabled] at invoked
  exact .inr ⟨m, caller, u, later, bound, ready, invoked, nonempty, charge, same, journal⟩

theorem physicalHeader (read : PhysicalRead) (gate : PhysicalGate) : PhysicalHeader := by
  intro r k n key run enabled i root s loop before live supply _ head buf
  rcases read run enabled before live head buf with cut |
      ⟨j, v, q, later, hi, valid, loaded, here, bytes, status, taken, same⟩
  · exact .inl cut
  rcases Nat.eq_or_lt_of_le hi with rfl | active
  · exact .inl same
  rcases gate run enabled active valid supply loaded here bytes status with cut |
      ⟨m, caller, u, advanced, bound, ready, invoked, nonempty, charge, held, journal⟩
  · exact .inl (cut.trans same)
  exact .inr ⟨m, caller, u, q, Nat.lt_trans later advanced, bound, ready, invoked, nonempty, charge,
    held.trans taken, by rw [journal, same]⟩

end Harness.Proofs.ServiceObservable.OnlineHistory
