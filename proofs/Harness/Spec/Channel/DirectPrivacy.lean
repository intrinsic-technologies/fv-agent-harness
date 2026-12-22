import Harness.Spec.Channel.Harness.Circuit

set_option autoImplicit false
namespace JobChannel.Direct

open Padded.Online (gap)

variable {β : Type}

def counted (xs : List β) (test : β → Bool) := (xs.filter test).length

def distance (xs : List β) (f g : β → Bool) := gap (counted xs f) (counted xs g)

theorem triangle (xs : List β) (a b c : β → Bool) :
    distance xs a c ≤ distance xs a b + distance xs b c := by
  unfold distance gap
  omega

theorem switch (xs : List β) (live ideal bad : β → Bool)
    (sim : ∀ z, live z = ideal z ∨ bad z = true) :
    distance xs live ideal ≤ counted xs bad := by
  unfold counted distance gap counted
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases sim x with h | h
    · rw [h]
      cases ideal x <;> cases bad x <;> simp <;> omega
    · rw [h]
      cases live x <;> cases ideal x <;> simp <;> omega

end JobChannel.Direct
