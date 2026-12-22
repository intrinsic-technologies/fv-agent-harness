import Harness.Spec.Channel.HTTPS.Progress
import Harness.Spec.Controller.UtfDecode

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.History

open _root_.JobChannel.Harness Provider Controller.UTF8

structure Segment (bs : Bytes) (tokens : Tokens) : Prop where
  utf : text bs = true
  reads : ∀ n ≥ bs.length, ∀ tail ts,
    Reads n tail ts → Reads n (bs ++ tail) (tokens ++ ts)

variable {xs ys : Bytes} {us vs : Tokens}

theorem textAppend (left : text xs = true) (right : text ys = true) :
    text (xs ++ ys) = true := by
  apply Units.text
  replace left := units left
  induction left with
  | nil => exact units right
  | ascii lo hi _ ih => exact .ascii lo hi ih
  | more h _ ih => rw [List.cons_append,List.append_assoc]; exact .more h ih

theorem Segment.append (left : Segment xs us) (right : Segment ys vs) :
    Segment (xs ++ ys) (us ++ vs) := by
  refine ⟨textAppend left.utf right.utf,?_⟩
  intro n le tail ts rest
  rw [List.length_append] at le
  rw [List.append_assoc,List.append_assoc]
  exact left.reads n (by omega) _ _ (right.reads n (by omega) _ _ rest)

theorem Segment.empty : Segment [] [] :=
  ⟨by decide,fun _ _ _ _ h => h⟩

theorem Segment.whole (s : Segment xs us) : Reads xs.length xs us := by
  simpa only [List.append_nil] using s.reads xs.length (Nat.le_refl _) [] [] (.endOfInput rfl)

theorem Segment.comma : Segment [44] [.comma] :=
  ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩

structure Decoded (model raw : Bytes) (pair : Bytes × Bytes) : Prop where
  success : pair.1 ≠ [] → ∃ a : Answer, decode model raw = some a ∧ pair.1 = a.body ∧
    (commands a.items ≠ [] → pair.2 ≠ [] →
      a.output ≠ [] ∧ Segment pair.2 (join (a.output.map Value.render)))

end JobChannel.HTTPS.Agent.ServiceElf.History
