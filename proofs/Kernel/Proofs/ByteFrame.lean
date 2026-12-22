import Kernel.Proofs.Memory
import X86Proofs.Program.ReadWrite.Store

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Window (a n : Nat) (p : Addr) : Prop := a ≤ p.toNat ∧ p.toNat < a+n

def Bytes (m : Ram) (a n : Nat) (f : Nat → UInt8) : Prop :=
  ∀ i, i < n → peek m (BitVec.ofNat 64 (a+i)) = some (f i)

variable {m m' : Ram} {P : Addr → Prop} {a b n k j : Nat} {f : Nat → UInt8}

theorem Bytes.frame (h : Bytes m a n f) (hf : Frame P m m') (lo : a+n ≤ 2^64)
    (hp : ∀ p, Window a n p → P p) : Bytes m' a n f := by
  intro i hi
  have hpi : Window a n (BitVec.ofNat 64 (a+i)) := by
    unfold Window; rw [addr_nat (by omega)]; omega
  exact (hf _ (hp _ hpi)).trans (h _ hi)

theorem away (m : Ram) (a : Nat) {n : Nat} (v : BitVec n) (high : a+n/8 ≤ 2^64)
    (d : ∀ p, Window a (n/8) p → ¬ P p) :
    Frame P m (memStore m (BitVec.ofNat 64 a) v) := by
  intro p hp
  apply memStore_getElem?_of_ne
  intro i hi eq
  subst p
  apply d _ _ hp
  unfold Window
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem word64_at (m : Ram) (a : Addr) (v : BitVec 64) :
    memLoad (memStore m a v) a 64 = v :=
  memLoad_memStore_of_le m a rfl (by decide) v

theorem copy_chunk (m : Ram) (a b : Nat) {n : Nat} (v : BitVec n) (size : n/8 ≤ 2^64)
    (src : ∀ i < n/8, peek m (BitVec.ofNat 64 (a+i)) = some (f i))
    (rd : v = memLoad m (BitVec.ofNat 64 a) n) :
    Bytes (memStore m (BitVec.ofNat 64 b) v) b (n/8) f := by
  intro i hi
  rw [BitVec.ofNat_add]
  refine Eq.trans (memStore_getElem?_self_of_le m (BitVec.ofNat 64 b) v size i hi) ?_
  rw [rd,storedByte_memLoad _ _ i hi,← BitVec.ofNat_add]
  change some ((peek m (BitVec.ofNat 64 (a+i))).getD 0) = _
  rw [src i hi]; rfl

theorem Bytes.append (h : Bytes m a n f)
    (j : Bytes m (a+n) k (fun i => f (n+i))) : Bytes m a (n+k) f := by
  intro i hi
  by_cases hl : i < n
  · exact h _ hl
  · have t := j (i-n) (by omega)
    rw [Nat.add_assoc,Nat.add_sub_cancel' (by omega : n ≤ i)] at t
    simpa only [Nat.add_sub_cancel' (by omega : n ≤ i)] using t

theorem store_zero_bytes (m : Ram) (a : Nat) :
    Bytes (memStore m (BitVec.ofNat 64 a) 0#64) a 8 (fun _ => 0) := by
  intro i hi
  rw [BitVec.ofNat_add]
  refine Eq.trans (memStore_getElem?_self m (BitVec.ofNat 64 a) 0#64 (by decide) i hi) ?_
  simp [storedByte]

end Kernel.Proofs.Direct
