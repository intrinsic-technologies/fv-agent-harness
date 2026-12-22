import Harness.Proofs.Guarantees.OnlineHistoryDriver
import Harness.Proofs.Guarantees.OnlineHistoryEdgesSpec
import Harness.Proofs.HighMainRejectJournalSpec
import Harness.Proofs.HighMainStable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open Harness.Proofs.Headline.Transport (Socket)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace Admission

variable {r : KernelRun} {k n i j m : Nat} {z : Socket} {root s u : Slot.CPU}

abbrev AtVisit (r : KernelRun) (k n i j : Nat) (z : Socket) (s : Slot.CPU) :=
  JournalLinked (k+i) r k j (k+n) (AppWalk.config r k) z s

def Stop (r : KernelRun) (k i n : Nat) : Prop :=
  tlsAttempts r k n = tlsAttempts r k i ∧ HighMain.WritePrefix r k i n Code.Failure.bytes

theorem stop (sent : SentQuiet) (run : HighMain.Run r k (k+n))
    (start : Link r k n i z s) (quiet : JournalQuiet r (k+i) (k+n))
    (calls : PostCalls r (k+i) (k+n)) : Stop r k i n := by
  have le : i ≤ n := Nat.le_of_add_le_add_left start.bound
  have same := noWrite sent run start le (Nat.le_refl n) calls
  exact ⟨quiet.same le, [], by rw [List.append_nil, same], List.nil_prefix⟩

theorem rejected (sent : SentQuiet) (failure : HighMain.JournalRejected)
    (run : HighMain.Run r k (k+n)) (start : Link r k n i z s)
    (le : i ≤ j) (last : AtVisit r k n i j z u)
    (bad : Code.Rejected root u (Main.bootKey r k)) : Stop r k i n := by
  have bound : j ≤ n := Nat.le_of_add_le_add_left last.bound
  have unchanged := noWrite sent run start le bound last.calls
  obtain ⟨quiet, sentAtCut⟩ := failure run last.bound last.toBoundary bad
  rw [Nat.add_sub_cancel_left] at sentAtCut
  refine ⟨(quiet.same bound).trans (last.quiet.same le), ?_⟩
  rcases sentAtCut with same | ⟨_, out, bytes, part⟩
  · exact ⟨[], by rw [List.append_nil, same, unchanged], List.nil_prefix⟩
  · exact ⟨out, by rw [bytes, unchanged], part⟩

theorem advance (walk : HighMain.JournalWalk) (run : HighMain.Run r k (k+n))
    (before : AtVisit r k n i j z s) (path : CertWalk s u) (safe : JournalTarget u.RIP) :
    (JournalQuiet r (k+i) (k+n) ∧ PostCalls r (k+i) (k+n)) ∨
      ∃ m, j ≤ m ∧ AtVisit r k n i m z u := by
  rcases walk run before.bound before.toBoundary path safe with ⟨q, c⟩ |
      ⟨l, le, bound, visit, q, c, _, _⟩
  · exact .inl ⟨before.quiet.join q, before.calls.append c⟩
  exact .inr ⟨l, le, visit, before.reach, bound, before.quiet.join q, before.calls.append c⟩

theorem restart (before : AtVisit r k n i j z s) : Link r k n j z s :=
  ⟨before.toBoundary, before.reach, before.bound, fun _ lo hi => by omega, .empty⟩

theorem extend (before : AtVisit r k n i j z s) (after : AtVisit r k n j m z u) :
    AtVisit r k n i m z u :=
  ⟨after.toBoundary, after.reach, after.bound, before.quiet.join after.quiet,
    before.calls.append after.calls⟩

end Admission

theorem gateAtCuts (walk : HighMain.JournalWalk) (clock : HighMain.RequestClock)
    (post : HighMain.RequestPost) (sample : AdmissionClock) (arrive : PostArrival)
    (failure : HighMain.JournalRejected) (taken : TakenQuiet) (sent : SentQuiet) :
    GateAtCuts := by
  intro r k n run i root s loop q before live supply body here bytes status
  obtain ⟨z, start, resting⟩ := live
  obtain ⟨p, y, a, pre, call, back⟩ := clock body here bytes status
  have target : JournalTarget a.RIP := by rw [call.request.pos.ip]; decide
  rcases Admission.advance walk run start (pre.join call.cert) target with ⟨quiet, calls⟩ |
      ⟨j, ij, issue⟩
  · exact .inl (Admission.stop sent run start quiet calls)
  rcases sample run (Admission.restart issue) call with ⟨quiet, calls⟩ |
      ⟨l, b, value, jl, returned, syscall, reading⟩
  · exact .inl (Admission.stop sent run start (issue.quiet.join quiet) (issue.calls.append calls))
  obtain ⟨u, test, stable, request, pc⟩ :=
    back (env := physicalEnv r k (k+n)) syscall reading
  have safe : JournalTarget u.RIP := by rw [pc.ip]; split <;> decide
  rcases Admission.advance walk run (Admission.extend issue returned) test safe with
      ⟨quiet, calls⟩ | ⟨m, lm, checked⟩
  · exact .inl (Admission.stop sent run start quiet calls)
  have im : i ≤ m := by omega
  split at pc
  · rename_i passed
    have valid : (Main.bootKey r k).isSome = true := by
      cases h : (Main.bootKey r k).isSome
      · simp [Main.checkTime, h] at passed
      · rfl
    obtain ⟨w, path, more, result⟩ := post supply request pc valid
    try dsimp only at result
    split at result
    · rename_i allowed
      obtain ⟨caller, posting⟩ := result
      rcases arrive run (Admission.restart checked) safe path posting with ⟨quiet, calls⟩ |
          ⟨d, md, last, calls, journal⟩
      · exact .inl (Admission.stop sent run start (checked.quiet.join quiet)
          (checked.calls.append calls))
      have limit : d ≤ n := Nat.le_of_add_le_add_left last.bound
      have total := checked.calls.append calls
      exact .inr ⟨d, caller, w, by omega, limit, ⟨z, last, (stable.trans more).rest resting⟩,
        posting, allowed.1, allowed.2, noRead taken run start (by omega) limit total.noRead,
        by rw [journal, checked.quiet.same im], noWrite sent run start (by omega) limit total⟩
    · have lastSafe : JournalTarget w.RIP := by
        obtain ⟨_, _, pos, _⟩ := result
        rw [pos.ip]
        decide
      rcases Admission.advance walk run checked path lastSafe with ⟨quiet, calls⟩ |
          ⟨d, md, last⟩
      · exact .inl (Admission.stop sent run start quiet calls)
      exact .inl (Admission.rejected sent failure run start (Nat.le_trans im md) last result)
  · exact .inl (Admission.rejected (root := root) sent failure run start im checked
      ⟨_, request.ctx, pc, request.status⟩)

end Harness.Proofs.ServiceObservable.OnlineHistory
