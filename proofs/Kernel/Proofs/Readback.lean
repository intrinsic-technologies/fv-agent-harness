import Kernel.Proofs.Guard
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m n : Ram} {P : Addr → Prop} {a b : Addr} {k l : Nat}

theorem read_back (m : Ram) (a : Addr) {k} (v : BitVec k) (whole : k % 8 = 0)
    (bound : k / 8 ≤ 2 ^ 64) : memLoad (memStore m a v) a k = v :=
  memLoad_memStore_of_le m a whole bound v

def Separate (a : Addr) (l : Nat) (b : Addr) (k : Nat) :=
  a.toNat + l ≤ 2^64 ∧ b.toNat + k ≤ 2^64 ∧
  (a.toNat + l ≤ b.toNat ∨ b.toNat + k ≤ a.toNat)

instance (a b : Addr) (l k : Nat) : Decidable (Separate a l b k) := by
  unfold Separate; infer_instance

theorem read_past (m : Ram) (a : Addr) {l} (v : BitVec l) (b : Addr) (k : Nat)
    (sep : Separate a (l/8) b (k/8)) :
    memLoad (memStore m a v) b k = memLoad m b k := by
  obtain ⟨lo,hi,disj⟩ := sep
  apply memLoad_congr
  intro i hi'
  apply congrArg (fun x : Option UInt8 => x.getD 0)
  apply memStore_getElem?_of_ne
  intro j hj eq
  have h := congrArg BitVec.toNat eq
  rw [addr_sum _ _ (by omega), addr_sum _ _ (by omega)] at h
  omega

theorem Frame.afterWrite (m : Ram) (a : Addr) {k} (v : BitVec k)
    (before : Frame P n m) (bounded : a.toNat + k/8 ≤ 2^64)
    (disj : ∀ p, P p → a.toNat ≤ p.toNat → p.toNat < a.toNat+k/8 → False) :
    Frame P n (memStore m a v) := by
  apply before.trans
  intro p hp
  apply memStore_getElem?_of_ne
  intro i hi eq
  subst p
  apply disj _ hp <;> rw [addr_sum _ _ (by omega)] <;> omega

macro "direct_readback " "[" facts:term,* "]" : tactic => `(tactic|
  simp (disch := first | decide +kernel | (unfold Separate; omega))
    [$[$facts:term],*, read_back, read_past])

macro "direct_frame " "[" facts:term,* "]" : tactic => `(tactic|
  (try simp only [$[$facts:term],*]
   repeat' first
     | exact Frame.refl _
     | (refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
        case refine_2 => simp [Window]; intros; omega)))

end Kernel.Proofs.Direct
