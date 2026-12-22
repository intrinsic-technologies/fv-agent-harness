import Harness.Proofs.Guarantees.ReplyHistoryStages
import Harness.Proofs.Guarantees.ReplyHistoryPostAlignmentSingle
import Harness.Proofs.PipeTransferJournal
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open ServiceObservable (readGroups)

variable {check : RoomCheck} {r : KernelRun} {k n i j : Nat} {P : Headers}
  {h next : History.State} {q body : Bytes} {x : TlsExchange} {xs : List TlsExchange}

private def Remaining (check : RoomCheck) (r : KernelRun) (k n i : Nat) (h : History.State) : Prop :=
  ∃ req trail out, Pipes.taken r k n .request = Pipes.taken r k i .request ++ req ∧
    tlsAttempts r k n = tlsAttempts r k i ++ trail ∧
    Pipes.sent r k n .reply = Pipes.sent r k i .reply ++ out ∧
    Located check r k n (tlsAttempts r k i).length (Pipes.sent r k i .reply) h req
      (readGroups trail) out

private theorem pending (le : i ≤ n) (before : tlsAttempts r k i <+: tlsAttempts r k n)
    (silent : Pipes.sent r k n .reply = Pipes.sent r k i .reply) :
    Remaining check r k n i h := by
  obtain ⟨req,taken⟩ := (Pipes.longer le r k .request).2
  obtain ⟨trail,posts⟩ := before
  exact ⟨req,trail,[],taken.symm,posts.symm,silent.trans (List.append_nil _).symm,.pending⟩

private theorem groups (nonempty : x.reads.reverse ≠ []) :
    readGroups (x :: xs) = x.reads.reverse :: readGroups xs := by
  cases eq : x.reads with
  | nil => exact False.elim (nonempty (by rw [eq]; rfl))
  | cons => simp only [readGroups,List.filter_cons,eq,List.isEmpty_cons,Bool.not_false,
      ↓reduceIte,List.map_cons]

private theorem Tried.requests (t : Tried r k i j h q x) (le : j ≤ n) :
    ∃ req, Pipes.taken r k n .request =
      Pipes.taken r k i .request ++ ((Frame.request q).bytes ++ req) := by
  obtain ⟨req,eq⟩ := (Pipes.longer le r k .request).2
  rw [t.request,List.append_assoc] at eq
  exact ⟨req,eq.symm⟩

private theorem Tried.measured {accepted : Bool} (t : Tried r k i j h q x)
    (posts : tlsAttempts r k n = tlsAttempts r k i ++ (x :: xs))
    (seen : Observation check r k n i h q x accepted) :
    Measured check r k n (tlsAttempts r k i).length (Pipes.sent r k i .reply)
      h q x.reads.reverse accepted := by
  refine ⟨x,?_,rfl,t.body,seen⟩
  apply t.aligned
  refine ⟨xs,?_⟩
  rw [t.attempts,List.append_assoc,List.singleton_append,posts]

private theorem nonempty (reply : Accepted r k n (Pipes.sent r k i .reply)
    h q x.reads.reverse next body) : x.reads.reverse ≠ [] := by
  intro empty
  exact reply.parsed (congrArg Http.response empty |>.trans (show Http.response [] = [] from rfl))

private theorem remaining
    (step : ∀ {i h}, i < n → P i h → Turn check r k n P i h)
    (le : i ≤ n) (here : P i h) : Remaining check r k n i h := by
  suffices go : ∀ fuel i h, n ≤ i + fuel → i ≤ n → P i h → Remaining check r k n i h from
    go n i h (by omega) le here
  intro fuel
  induction fuel with
  | zero =>
    intro i h bound ok _
    have atEnd : i = n := by omega
    subst i
    exact pending (Nat.le_refl _) List.prefix_rfl rfl
  | succ fuel ih =>
    intro i h bound ok header
    rcases Nat.eq_or_lt_of_le ok with eq | lt
    · subst i
      exact pending (Nat.le_refl _) List.prefix_rfl rfl
    cases step lt header with
    | pending before silent => exact pending ok before silent
    | @unavailable out same sent piece =>
      obtain ⟨req,reads⟩ := (Pipes.longer ok r k .request).2
      exact ⟨req,[],out,reads.symm,same.trans (List.append_nil _).symm,sent,.unavailable piece⟩
    | @error j q x out tried hi last valid cause sent piece =>
      obtain ⟨req,reads⟩ := tried.requests hi
      have posts := last.trans tried.attempts
      refine ⟨_,[x],out,reads,posts,sent,?_⟩
      by_cases empty : x.reads.reverse = []
      · have none : x.reads = [] := by simpa using congrArg List.reverse empty
        have eq : readGroups [x] = [] := by simp [readGroups,none]
        rw [eq]
        exact .unavailable piece
      rw [groups empty]
      refine Located.error tried.admitted valid ?_ piece
      rcases cause with clock | parse | ⟨failed,seen⟩
      · exact .inl clock
      · exact .inr (.inl parse)
      · exact .inr (.inr ⟨failed,tried.measured posts seen⟩)
    | @writing j q x next body out tried hi last reply test sent piece =>
      obtain ⟨req,reads⟩ := tried.requests hi
      have posts := last.trans tried.attempts
      refine ⟨_,[x],out,reads,posts,sent,?_⟩
      rw [groups (nonempty reply)]
      exact .writing reply (tried.measured posts test) piece
    | @complete j q x next body tried later hi reply test sent again =>
      obtain ⟨req,trail,out,reads,posts,writes,tail⟩ := ih j next (by omega) hi again
      rw [tried.request,List.append_assoc] at reads
      rw [tried.attempts,List.append_assoc,List.singleton_append] at posts
      rw [sent,List.append_assoc] at writes
      rw [tried.attempts,List.length_append,List.length_singleton,sent] at tail
      refine ⟨_,x :: trail,_,reads,posts,writes,?_⟩
      rw [groups (nonempty reply)]
      exact .complete reply (tried.measured posts test) tail

theorem compose (check : RoomCheck) : Composition check := by
  intro stages r ed pin t cov lib
  rcases (ProcessCut.start r t).2 with first | ⟨eq,_⟩
  · obtain ⟨P,init,step⟩ := stages r ed pin _ _ first (ProcessCut.covered cov)
      (by rw [Nat.add_sub_of_le (ProcessCut.start r t).1]; exact lib)
    rcases init with empty | ⟨i,le,header,sent,taken,attempts⟩
    · rw [LocatedAt,empty]
      exact .pending
    obtain ⟨req,trail,out,reads,posts,writes,tail⟩ := remaining step le header
    rw [taken,List.nil_append] at reads
    rw [attempts,List.nil_append] at posts
    rw [sent,List.nil_append] at writes
    rw [attempts,List.length_nil,sent] at tail
    rw [LocatedAt,reads,posts,writes]
    exact tail
  · rw [LocatedAt,eq,Nat.sub_self]
    exact .pending

end Harness.Proofs.ReplyHistory
