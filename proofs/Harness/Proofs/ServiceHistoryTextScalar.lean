import Harness.Proofs.ServiceHistoryTextTrail

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

open _root_.JobChannel.Harness

def trails (x : UInt8) : Bytes → Bool
  | [] => false
  | y :: ys =>
    decide ((y :: ys).length = widthAfter x) && special x y && (y :: ys).all cont

section
omit [Bindings] translation events [MemoryModel σ]

theorem scalar_iff (valid : 194 ≤ x.toNat ∧ x.toNat ≤ 244) :
    trails x (y :: bs) = true ↔ Scalar x y bs := by
  rw [trails,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,special_iff,List.all_eq_true]
  simp only [cont,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨size,a,b,c,d⟩,checks⟩
    exact ⟨valid.1,valid.2,size,checks,a,b,c,d⟩
  · intro h
    exact ⟨⟨h.count,h.shortest3,h.scalar3,h.shortest4,h.scalar4⟩,h.checked⟩

theorem head_eq (x : UInt8) (bs : Bytes) :
    text (x :: bs) =
      if x = 0 then false else if x.toNat < 128 then text bs else
      if 194 ≤ x.toNat ∧ x.toNat ≤ 244 then
        trails x (bs.take (widthAfter x)) && text (bs.drop (widthAfter x)) else false := by
  apply Bool.eq_iff_iff.mpr
  rw [text_iff]
  constructor
  · intro u
    cases u with
    | ascii lo hi tail => rw [ite_eq_right lo,ite_eq_left hi]; exact tail.text
    | more h tail =>
      have nz : x ≠ 0 := by
        intro z
        have bad := h.low
        rw [z] at bad
        contradiction
      have hi : ¬ x.toNat < 128 := by have := h.low; omega
      rw [ite_eq_right nz,ite_eq_right hi,ite_eq_left ⟨h.low,h.high⟩,
        ← h.count,List.take_left,List.drop_left,Bool.and_eq_true]
      exact ⟨(scalar_iff ⟨h.low,h.high⟩).mpr h,tail.text⟩
  · intro ok
    split at ok
    · contradiction
    rename_i nz
    split at ok
    · rename_i hi
      exact .ascii nz hi (units ok)
    split at ok
    · rename_i valid
      rw [Bool.and_eq_true] at ok
      have eq := List.take_append_drop (widthAfter x) bs
      cases e : bs.take (widthAfter x) with
      | nil => rw [e] at ok; exact False.elim (Bool.false_ne_true ok.1)
      | cons y ys =>
        rw [e] at ok eq
        exact congrArg (List.cons x) eq ▸
          (Units.more ((scalar_iff valid).mp ok.1) (units ok.2))
    · contradiction

theorem widthSize (x : UInt8) : 0 < widthAfter x ∧ widthAfter x < 2^32 := by
  unfold widthAfter
  split <;> first | omega | (split <;> omega)
end

variable [DataModel σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Text
