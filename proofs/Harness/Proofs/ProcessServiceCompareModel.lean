import Harness.Spec.Service.HistoryModel
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace Harness.Proofs.ProcessServiceCompare

open JobChannel (Bytes replyMax fits)
open JobChannel.Harness
open JobChannel.HTTPS.Agent.ServiceElf.History

attribute [local irreducible] providerEnd

structure Aligned (s t : State) : Prop where
  turns : s.turns = t.turns
  seen : s.seen = t.seen

theorem Aligned.symm {s t : State} (a : Aligned s t) : Aligned t s :=
  ⟨a.turns.symm, a.seen.symm⟩

def CrossesCapacity (short long batch fragment : Bytes) : Prop :=
  (∃ items, readItems batch = some items ∧ (commands items).isEmpty = false) ∧
  fragment ≠ [] ∧
  short.length + 1 + fragment.length ≤ 4 * replyMax + providerEnd.length ∧
  4 * replyMax + providerEnd.length < long.length + 1 + fragment.length

theorem CrossesCapacity.lt {short long batch fragment : Bytes}
    (h : CrossesCapacity short long batch fragment) :
    short.length < long.length := by
  obtain ⟨_,_,lo,hi⟩ := h
  omega

theorem admitted {s : State} {q : Bytes} (ok : (check s q).2 ≠ []) :
    (check s q).1.mode = .awaiting ∧
    (check s q).1.turns = s.turns + 1 ∧ (check s q).1.seen = s.seen ∧
    (check s q).2.length = (check s q).1.provider.length + providerEnd.length := by
  unfold check at ok ⊢
  split at ok
  · rename_i valid
    rw [ite_eq_left valid]
    cases eq : splitQuery s q with
    | none => simp [eq, close] at ok
    | some result =>
      obtain ⟨proj, bytes⟩ := result
      simp only [eq] at ok ⊢
      split
      · exact ⟨rfl, rfl, rfl, List.length_append⟩
      · rename_i full
        rw [ite_eq_right full] at ok
        exact (ok rfl).elim
  · exact (ok rfl).elim

theorem inspectedBatch {s : State} {decode : Decoder} {raw : Bytes}
    (ok : (reply decode s raw).2 ≠ []) :
    fits (4 * replyMax) raw.length ∧ fits replyMax (decode raw).1.length ∧
    ∃ items fresh, readItems (decode raw).1 = some items ∧ inspect items s.seen = some fresh := by
  unfold reply at ok
  split at ok
  · rename_i accepted
    unfold deliver at ok
    split at ok
    · rename_i bound
      cases read : readItems (decode raw).1 with
      | none => simp [read, close] at ok
      | some items =>
        cases known : inspect items s.seen with
        | none => simp [read, known, close] at ok
        | some fresh => exact ⟨accepted.2, bound, items, fresh, rfl, known⟩
    · exact (ok rfl).elim
  · exact (ok rfl).elim

private theorem delivered {s t : State} {short long batch fragment : Bytes}
    (a : Aligned s t)
    (len : short.length = s.provider.length + providerEnd.length)
    (len' : long.length = t.provider.length + providerEnd.length)
    (ok : (deliver s batch fragment).2 ≠ []) :
    let x := deliver s batch fragment
    let y := deliver t batch fragment
    x.2 = batch ∧
    ((x.2 = y.2 ∧ Aligned x.1 y.1) ∨
      (y.2 = [] ∧ CrossesCapacity short long batch fragment)) := by
  dsimp only
  simp only [deliver, ← a.seen] at ok ⊢
  split
  · cases item : readItems batch with
    | none => simp [item, close] at ok
    | some items =>
      simp only [item] at ok ⊢
      cases inspected : inspect items s.seen with
      | none => simp [inspected, close] at ok
      | some fresh =>
        simp only [inspected] at ok ⊢
        split
        · exact ⟨rfl, .inl ⟨rfl, a.turns, rfl⟩⟩
        · rename_i calls
          split
          · rename_i room
            split
            · exact ⟨rfl, .inl ⟨rfl, a.turns, rfl⟩⟩
            · rename_i full
              obtain ⟨live, fits⟩ := room
              have tooBig : ¬ t.provider.length + 1 + fragment.length ≤ 4 * replyMax :=
                fun h => full ⟨live, h⟩
              exact ⟨rfl, .inr ⟨rfl, ⟨items, item, Bool.eq_false_iff.mpr calls⟩,
                live, by omega, by omega⟩⟩
          · rename_i full
            simp [calls, full, close] at ok
  · rename_i bad
    simp [bad, close] at ok

theorem compareConversion {s t : State} {q q' raw : Bytes} {decode : Decoder}
    (a : Aligned s t) (posted : (check s q).2 ≠ []) (posted' : (check t q').2 ≠ [])
    (ok : (reply decode (check s q).1 raw).2 ≠ []) :
    let x := reply decode (check s q).1 raw
    let y := reply decode (check t q').1 raw
    x.2 = (decode raw).1 ∧
    ((x.2 = y.2 ∧ Aligned x.1 y.1) ∨
      (y.2 = [] ∧ CrossesCapacity (check s q).2 (check t q').2
        (decode raw).1 (decode raw).2)) := by
  obtain ⟨mode, turn, seen, len⟩ := admitted posted
  obtain ⟨mode', turn', seen', len'⟩ := admitted posted'
  have same : Aligned (check s q).1 (check t q').1 :=
    ⟨by rw [turn, turn', a.turns], by rw [seen, seen', a.seen]⟩
  dsimp only
  simp only [reply, mode, mode', true_and] at ok ⊢
  split at ok
  · rename_i valid
    simp only [valid, ↓reduceIte]
    exact delivered same len len' ok
  · exact (ok rfl).elim

end Harness.Proofs.ProcessServiceCompare
