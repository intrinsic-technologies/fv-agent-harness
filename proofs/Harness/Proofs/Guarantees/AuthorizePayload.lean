import Harness.Proofs.Guarantees.AuthorizeSend
import Harness.Proofs.Guarantees.AuthorizeSamples

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel (Bytes)

variable {r : KernelRun} {k stop start : Nat} {input rest : Bytes}
    {ws vs pre post : List TlsWrite} {w : TlsWrite}

def Paid (w : TlsWrite) : Prop :=
  ∃ count, w.result = some count ∧ 0 < count ∧ count.toNat ≤ w.bytes.length

def SampledList (r : KernelRun) (k stop : Nat) (ws : List TlsWrite) : Prop :=
  ∀ w ∈ ws, SampledWrite r k stop w

theorem SampledList.split (h : SampledList r k stop (ws ++ vs)) :
    SampledList r k stop ws ∧ SampledList r k stop vs :=
  ⟨fun w mem => h w (List.mem_append.mpr (.inl mem)),
   fun w mem => h w (List.mem_append.mpr (.inr mem))⟩

theorem splitBuffers (eq : ws ++ vs = pre ++ w :: post) :
    (∃ tail, ws = pre ++ w :: tail) ∨
      (∃ before, pre = ws ++ before ∧ vs = before ++ w :: post) := by
  rcases List.append_eq_append_iff.mp eq with ⟨before,h,b⟩ | ⟨tail,h,b⟩
  · exact .inr ⟨before,h,b⟩
  cases tail with
  | nil =>
    rw [List.append_nil] at h
    exact .inr ⟨[],by rw [h,List.append_nil],b.symm⟩
  | cons x xs =>
    obtain ⟨rfl,_⟩ := List.cons.inj b
    exact .inl ⟨xs,h⟩

private theorem splitLast {v : TlsWrite} (eq : ws ++ [v] = pre ++ w :: post) :
    (∃ tail, ws = pre ++ w :: tail) ∨ (pre = ws ∧ w = v ∧ post = []) := by
  rcases splitBuffers eq with left | ⟨before,h,b⟩
  · exact .inl left
  cases before with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj b
    exact .inr ⟨h.trans (List.append_nil _),rfl,rfl⟩
  | cons x xs =>
    have len := congrArg List.length b
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    omega

structure BufferAt (r : KernelRun) (start : Nat) (input : Bytes)
    (pre : List TlsWrite) (w : TlsWrite) : Prop where
  entry : Offered r start (input.drop (pre.flatMap TlsWrite.accepted).length) w
  bytes : w.bytes = (input.drop (pre.flatMap TlsWrite.accepted).length).take 16384

private theorem atEnd (eq : ws.flatMap TlsWrite.accepted ++ rest = input)
    (sample : SampledWrite r k stop w) (entry : Offered r start rest w) :
    BufferAt r start input ws w := by
  subst input
  constructor
  · rw [List.drop_left]; exact entry
  · rw [List.drop_left]; exact sample.buffer entry.args

theorem PaidWrites.account (tr : PaidWrites r start input ws rest)
    (seen : SampledList r k stop ws) :
    ws.flatMap TlsWrite.accepted ++ rest = input ∧
    ∀ pre w post, ws = pre ++ w :: post → BufferAt r start input pre w ∧ Paid w := by
  induction tr with
  | nil =>
    refine ⟨rfl,?_⟩
    intro pre w post eq
    cases pre <;> contradiction
  | @step ws rest w count prior entry result pos bounded ih =>
    obtain ⟨left,right⟩ := seen.split
    obtain ⟨before,calls⟩ := ih left
    have sample := right w List.mem_cons_self
    have bytes := sample.buffer entry.args
    refine ⟨?_,?_⟩
    · have fit : count.toNat ≤ 16384 := by rw [List.length_take] at bounded; omega
      rw [List.flatMap_append,List.flatMap_singleton,TlsWrite.accepted,result,bytes]
      simp only [Option.getD,List.take_take,Nat.min_eq_left fit,List.append_assoc,
        List.take_append_drop]
      exact before
    · intro pre v post eq
      rcases splitLast eq with ⟨tail,h⟩ | ⟨rfl,rfl,rfl⟩
      · exact calls pre v tail h
      · exact ⟨atEnd before sample entry, count,result,pos,by rw [bytes]; exact bounded⟩

theorem PaidWrites.complete (tr : PaidWrites r start input ws [])
    (seen : SampledList r k stop ws) : ws.flatMap TlsWrite.accepted = input := by
  simpa only [List.append_nil] using (tr.account seen).1

theorem SendCut.bufferAt (tr : SendCut r start input ws)
    (seen : SampledList r k stop ws) (eq : ws = pre ++ w :: post) :
    BufferAt r start input pre w ∧ (post ≠ [] → Paid w) := by
  cases tr with
  | between prior =>
    obtain ⟨buf,paid⟩ := (prior.account seen).2 pre w post eq
    exact ⟨buf,fun _ => paid⟩
  | @last ws rest v prior entry =>
    obtain ⟨left,right⟩ := seen.split
    obtain ⟨before,calls⟩ := prior.account left
    rcases splitLast eq with ⟨tail,h⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨buf,paid⟩ := calls pre w tail h
      exact ⟨buf,fun _ => paid⟩
    · exact ⟨atEnd before (right _ List.mem_cons_self) entry,fun ne => (ne rfl).elim⟩

end Harness.Proofs.ServiceObservable
