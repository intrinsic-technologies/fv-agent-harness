import Harness.Spec.Service.HistoryField
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.History
open _root_.JobChannel.Harness Controller.UTF8

variable {b : UInt8} {xs ys raw : Bytes}

private theorem splitUnit (valid : Units raw) (ascii : b.toNat < 128)
    (eq : raw = xs ++ b :: ys) : Units xs ∧ Units ys := by
  induction valid generalizing xs with
  | nil => simp at eq
  | @ascii x tail lo hi next ih =>
    cases xs with
    | nil =>
      cases eq
      exact ⟨.nil,next⟩
    | cons c cs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨left,right⟩ := ih e
      exact ⟨.ascii lo hi left,right⟩
  | @more x y zs tail scalar next ih =>
    cases xs with
    | nil =>
      cases eq
      have := scalar.low
      omega
    | cons c cs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      rcases List.append_eq_append_iff.mp e with ⟨more,rfl,h⟩ | ⟨more,part,tailEq⟩
      · obtain ⟨left,right⟩ := ih h
        exact ⟨.more scalar left,right⟩
      · cases more with
        | nil =>
          rw [List.append_nil] at part
          subst cs
          obtain ⟨left,right⟩ := ih (xs := []) tailEq.symm
          exact ⟨by simpa using Units.more scalar left,right⟩
        | cons a rest =>
          cases tailEq
          have := (scalar.checked b (by rw [part]; simp)).1
          omega

theorem textSplit {c : UInt8} (lo : c ≠ 0) (hi : c.toNat < 128) :
    text (xs ++ c :: ys) = true ↔ text xs = true ∧ text ys = true := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := splitUnit (units h) hi rfl
    exact ⟨l.text,r.text⟩
  · rintro ⟨l,r⟩
    exact textAppend l (Units.ascii lo hi (units r)).text

end JobChannel.HTTPS.Agent.ServiceElf.History
