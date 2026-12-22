import Harness.Proofs.Guarantees.AuthorizePath
import Harness.Proofs.Guarantees.AuthorizeExchange
import Harness.Proofs.Guarantees.RetainedDecode
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
attribute [local irreducible] Harness.Spec.Runtime.Run.state Decode.fn

variable {r : KernelRun} {k n : Nat} {xs ys : List TlsExchange} {x : TlsExchange}
    {key used q : Bytes} {s : Main.Loop}

private theorem observeBound {i : Nat} (prev : ∀ x ∈ xs, x.tick ≤ i) :
    ∀ x ∈ observeTls r i xs, x.tick ≤ i+1 := by
  have old : ∀ x ∈ xs, x.tick ≤ i+1 := fun x hx => Nat.le.step (prev x hx)
  have head : (xs.headD {tick := i+1, body := []}).tick ≤ i+1 := by
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x xs => exact old x List.mem_cons_self
  have rest : ∀ x ∈ xs.drop 1, x.tick ≤ i+1 := by
    cases xs with
    | nil => simp
    | cons x xs =>
      intro a ha
      exact old a (List.mem_cons_of_mem _ (show a ∈ xs from ha))
  simp only [observeTls]
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact old _ hx
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head
    · exact rest _ hx
  split
  · split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact head
      · exact rest _ hx
    · exact old
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head
    · exact rest _ hx
  · exact old

theorem exchangeBound (mem : x ∈ tlsAttempts r k n) : x.tick ≤ k+n := by
  have all : ∀ x ∈ (List.range n).foldl (fun xs i => observeTls r (k+i) xs) [],
      x.tick ≤ k+n := by
    clear mem
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact observeBound ih
  exact all x (List.mem_reverse.mp mem)

private theorem priorReply (retained : Retained) {h next : History.State} {raw body : Bytes}
    (reply : History.reply Decode.fn h raw = (next,body)) (ok : body ≠ []) :
    ∃ answer fragment,
      JobChannel.HTTPS.decode (History.config []).model raw = some answer ∧
      ProviderHistory.retained raw = some fragment ∧
      (History.deliver h answer.body fragment).1 = next := by
  have nonempty : (History.reply Decode.fn h raw).2 ≠ [] := by rw [reply]; exact ok
  unfold History.reply at nonempty reply
  split at nonempty
  · rename_i enabled
    rw [ite_eq_left enabled] at reply
    unfold History.deliver at nonempty
    split at nonempty
    · rename_i len
      have valid : (Decode.fn raw).1 ≠ [] := by
        intro empty
        rw [empty] at len
        exact (Nat.lt_irrefl 0) len.1
      obtain ⟨a,parsed,batch,_⟩ := (Decode.fn_decoded raw).success valid
      exact ⟨a,_,parsed,retained raw valid,by rw [← batch,reply]⟩
    · exact (nonempty rfl).elim
  · exact (nonempty rfl).elim

private theorem admittedHead (frames : Pipes.Frames r k n) (mem : x ∈ tlsAttempts r k n)
    (admission : Admitted r k used s q x) (calls : SendOrder r key x)
    (later : ys ≠ [] → ∃ answer fragment,
      JobChannel.HTTPS.decode (History.config []).model (Http.response x.reads.reverse) = some answer ∧
      ProviderHistory.retained (Http.response x.reads.reverse) = some fragment ∧
      authorizedPosts r k key (History.deliver (History.check s.history q).1 answer.body fragment).1
        (used ++ (Frame.request q).bytes) ys) :
    authorizedPosts r k key s.history used (x :: ys) := by
  have bound := exchangeBound mem
  have before := frames.cut (t := x.tick-k) (by omega)
  exact ⟨q,admission.consumed,admission.consumed.trans (before.account .request).2.1,
    admission.body,admission.nonempty,calls.authorized mem,later⟩

private theorem prepend (retained : Retained) (frames : Pipes.Frames r k n)
    (tr : Turns r k key xs used s) (present : ∀ x ∈ xs, x ∈ tlsAttempts r k n)
    (tail : authorizedPosts r k key s.history used ys) :
    authorizedPosts r k key History.initial [] (xs ++ ys) := by
  induction tr generalizing ys with
  | initial => exact tail
  | @advance earlier used s q x next body prev admission calls reply ok ih =>
    rw [List.append_assoc,List.singleton_append]
    apply ih (fun y hy => present y (List.mem_append.mpr (.inl hy)))
    apply admittedHead frames (present x (List.mem_append.mpr (.inr List.mem_cons_self))) admission calls
    intro _
    obtain ⟨a,f,parsed,kept,hist⟩ := priorReply retained reply ok
    exact ⟨a,f,parsed,kept,by rw [hist]; exact tail⟩

theorem Turns.balance (tr : Turns r k key xs used s) :
    (xs.map fun x => x.body.length).sum + s.remaining = JobChannel.HTTPS.allowance := by
  induction tr with
  | initial => exact Nat.zero_add _
  | @advance earlier used s q x next body prev admission calls reply ok ih =>
    have bound := admission.charge
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Nat.add_zero,Main.Loop.booked]
    omega

theorem Path.posts (retained : Retained) (frames : Pipes.Frames r k n)
    (tr : Path r k key xs) (observed : tlsAttempts r k n = xs) :
    authorizedPosts r k key History.initial [] xs ∧
      (xs.map fun x => x.body.length).sum ≤ JobChannel.HTTPS.allowance := by
  cases tr with
  | between prev =>
    have h := prepend retained frames prev (fun x hx => observed.symm ▸ hx) (ys := []) trivial
    rw [List.append_nil] at h
    exact ⟨h,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq prev.balance)⟩
  | @pending earlier used s q x prev admission calls =>
    have present : ∀ y ∈ earlier ++ [x], y ∈ tlsAttempts r k n := by rw [observed]; simp
    constructor
    · apply prepend retained frames prev (fun y hy => present y (List.mem_append.mpr (.inl hy)))
      exact admittedHead frames (present x (by simp)) admission calls (fun ne => (ne rfl).elim)
    · have before := prev.balance
      have bound := admission.charge
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,Nat.add_zero]
      omega

end Harness.Proofs.ServiceObservable
