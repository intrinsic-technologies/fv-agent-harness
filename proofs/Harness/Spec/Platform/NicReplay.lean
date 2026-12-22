import Kernel.Spec.Ena

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Nic
open X86.Machine Kernel.Spec Kernel.Spec.Ena Kernel.Spec.Layout

def Agree (c : Ena.Config) (a b : Ram) := ∀ x, c.writable x → a[x]? = b[x]?

def mask (c : Ena.Config) (m : Ram) := m.filter fun x _ => decide (c.writable x)

theorem mask_at (c : Ena.Config) (m : Ram) (x : BitVec 64) :
    (mask c m)[x]? = if c.writable x then m[x]? else none := by
  rw [mask, Std.ExtHashMap.getElem?_filter]
  simp only [Std.ExtHashMap.getKey_eq]
  by_cases h : c.writable x <;> cases m[x]? <;> simp [h]

theorem mask_agree (c : Ena.Config) (m : Ram) : Agree c (mask c m) m :=
  fun x h => by rw [mask_at, ite_eq_left h]

theorem mask_eq {c : Ena.Config} {a b : Ram} : mask c a = mask c b ↔ Agree c a b := by
  constructor
  · intro h x hx
    rw [← mask_agree c a x hx, ← mask_agree c b x hx, h]
  · intro h
    apply Std.ExtHashMap.ext_getElem?
    intro x
    rw [mask_at, mask_at]
    split
    · exact h x ‹_›
    · rfl

theorem replayWrites_agree {c : Ena.Config} {a b : Ram} (h : Agree c a b) (ws : List DmaWrite) :
    Agree c (replayWrites a ws) (replayWrites b ws) := by
  induction ws generalizing a b with
  | nil => exact h
  | cons w ws ih =>
    apply ih
    intro x hx
    simp only [Std.ExtHashMap.getElem?_insert, h x hx]

end JobChannel.HTTPS.Agent.Nic
