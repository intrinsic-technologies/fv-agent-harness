import Kernel.Proofs.FxStateUserInstrCom
import Kernel.Proofs.FxStateUserInstrExact
import X86Proofs.Core.X87
import X86.Helpers.FP87.Add
import X86.Helpers.FP87.Subtract
import X86.Helpers.FP87.Multiply
import X86.Helpers.FP87.Divide

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {α β γ : Type}

theorem assocBind {m : Action α} {g : α → Action γ} {k : γ → Action β}
    (h : Uniform (m >>= fun x => g x >>= k)) : Uniform ((m >>= g) >>= k) := by
  rw [bind_assoc]
  exact h

theorem pureBind {x : α} {k : α → Action β} (h : Uniform (k x)) : Uniform (pure x >>= k) := by
  rw [pure_bind]
  exact h

theorem iteBind (c : Prop) [Decidable c] {a b : Action α} {k : α → Action β}
    (ha : c → Uniform (a >>= k)) (hb : ¬c → Uniform (b >>= k)) :
    Uniform ((if c then a else b) >>= k) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem iteBindPos {c : Prop} [Decidable c] {a b : Action α} {k : α → Action β}
    (hc : c) (ha : Uniform (a >>= k)) : Uniform ((if c then a else b) >>= k) := by
  split
  · exact ha
  · contradiction

theorem iteBindNeg {c : Prop} [Decidable c] {a b : Action α} {k : α → Action β}
    (hc : ¬c) (hb : Uniform (b >>= k)) : Uniform ((if c then a else b) >>= k) := by
  split
  · contradiction
  · exact hb

theorem itePos {c : Prop} [Decidable c] {a b : Action α} (hc : c) (ha : Uniform a) :
    Uniform (if c then a else b) := by
  split
  · exact ha
  · contradiction

theorem iteNeg {c : Prop} [Decidable c] {a b : Action α} (hc : ¬c) (hb : Uniform b) :
    Uniform (if c then a else b) := by
  split
  · contradiction
  · exact hb

theorem diteBind (c : Prop) [Decidable c] {a : c → Action α} {b : ¬c → Action α}
    {k : α → Action β} (ha : ∀ h, Uniform (a h >>= k)) (hb : ∀ h, Uniform (b h >>= k)) :
    Uniform (dite c a b >>= k) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem dite' (c : Prop) [Decidable c] {a : c → Action α} {b : ¬c → Action α}
    (ha : ∀ h, Uniform (a h)) (hb : ∀ h, Uniform (b h)) : Uniform (dite c a b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem liftBind {e : Except (Runtime.Error Empty) α} {v : α} {k : α → Action β}
    (h : e = .ok v) (hk : Uniform (k v)) : Uniform (liftM e >>= k) := by
  subst h
  exact pureBind hk

theorem liftExBind {e : Except (Runtime.Error Empty) α} {k : α → Action β}
    (h : ∃ v, e = .ok v) (hk : ∀ v, Uniform (k v)) : Uniform (liftM e >>= k) := by
  obtain ⟨v, hv⟩ := h
  exact liftBind hv (hk v)

theorem liftLeaf {e : Except (Runtime.Error Empty) α} {v : α} (h : e = .ok v) :
    Uniform (liftM e : Action α) :=
  Uniform.lift h

theorem assertBind {c : Bool} {k : Unit → Action β} (h : c = true) (hk : Uniform (k ())) :
    Uniform ((Runtime.assert c : Action Unit) >>= k) := by
  rw [assert_of_true h]
  exact pureBind hk

theorem assertLeaf {c : Bool} (h : c = true) : Uniform (Runtime.assert c : Action Unit) := by
  rw [assert_of_true h]
  exact Uniform.pure ()

theorem readLeaf {v : BusCpu → α} {m : Action α} (run : ∀ s, m.run s = (.ok (v s), s))
    (same : ∀ s z, v (overlay s z) = v s) : Uniform m :=
  Uniform.read run same

theorem precisionGap :
    Uniform (Unimplemented_Feature "x87 precision control 01 (reserved)" false true : Action Unit) :=
  fun s _ => ⟨_,s,.failed (.gap "unimplemented feature: x87 precision control 01 (reserved)"
    (by decide +kernel)) (.refl s),fun _ => rfl⟩

theorem precisionGapBind {k : Unit → Action β} :
    Uniform ((Unimplemented_Feature "x87 precision control 01 (reserved)" false true :
      Action Unit) >>= k) := by
  intro s _
  exact ⟨_,s,.failed (.gap "unimplemented feature: x87 precision control 01 (reserved)"
    (by decide +kernel)) (.refl s),fun _ => specM_bind_run_error _ _ rfl⟩

theorem rememberOk {ε : Type} {a : Except ε α} {v : α} (h : a = .ok v) :
    Runtime.remember a = .ok ⟨v, h⟩ := by
  subst h
  rfl

theorem bitOk (b : Bool) : X86.Helpers.Bit b = .ok (if b then 1 else 0) := by
  cases b <;> rfl

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
