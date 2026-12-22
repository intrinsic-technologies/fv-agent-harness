import Kernel.Proofs.FlowCertFeature
import Kernel.Proofs.FlowCertQueuePayload

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def featureBase (m : Ram) (a : Nat) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    (bump a) 0#64) (bump (a+56)) 0#64) (bump (a+48)) 0#64) (bump (a+40)) 0#64)
    (bump (a+32)) 0#64) (bump (a+24)) 0#64) (bump (a+16)) 0#64) (bump (a+8)) 0#64

def featureStart (m : Ram) (a : Nat) (op id : BitVec 8) :=
  memStore (memStore (featureBase m a) (bump (a+2)) op) (bump (a+17)) id

def featureBody (m : Ram) (a : Nat) (op id : BitVec 8) (x y : BitVec 32) :=
  memStore (memStore (featureStart m a op id) (bump (a+20)) x) (bump (a+24)) y

def featureHeadByte (op id : BitVec 8) (i : Nat) :=
  if 17 ≤ i ∧ i < 18 then storedByte id (i-17)
  else if 2 ≤ i ∧ i < 3 then storedByte op (i-2)
  else 0

variable {m n : Ram} {a i k : Nat} {op id : BitVec 8} {x y : BitVec 32}

theorem featureBaseBytes (m : Ram) (fit : a+64 ≤ 2^64) :
    Bytes (featureBase m a) a 64 (fun _ => 0) := by
  intro i hi
  unfold featureBase bump
  iterate 8
    rw [zeroWordAt _ _ _ (by rw [addr_nat (by omega)]; omega),addr_nat (by omega),
      addr_nat (by omega)]
    split
    · rfl
  omega

theorem featurePatch (m : Ram) {w : Nat} (v : BitVec w) (fit : a+64 ≤ 2^64)
    (width : k < 64 ∧ k+w/8 ≤ 64) (hi : i < 64) :
    peek (memStore m (bump (a+k)) v) (bump (a+i)) =
      if k ≤ i ∧ i < k+w/8 then some (storedByte v (i-k)) else peek m (bump (a+i)) := by
  have addr : (bump (a+k)).toNat = a+k := addr_nat (by omega)
  rw [peekValue _ _ _ _ (by omega),addr]
  unfold bump
  rw [addr_nat (by omega),Nat.add_sub_add_left]
  split <;> split <;> first | rfl | omega

theorem featureStartBytes (m : Ram) (fit : a+64 ≤ 2^64) (op id : BitVec 8) :
    Bytes (featureStart m a op id) a 64 (featureHeadByte op id) := by
  intro i hi
  change peek (featureStart m a op id) (bump (a+i)) = _
  unfold featureStart featureHeadByte
  rw [featurePatch _ _ fit (by decide) hi,featurePatch _ _ fit (by decide) hi]
  have zero : peek (featureBase m a) (bump (a+i)) = some 0 := featureBaseBytes m fit i hi
  rw [zero]
  simp only [Nat.reduceDiv,Nat.reduceAdd]
  split <;> first | rfl | (split <;> rfl)

theorem featureBodyBytes (m : Ram) (fit : a+64 ≤ 2^64) (op id : BitVec 8) (x y : BitVec 32) :
    Bytes (featureBody m a op id x y) a 64 (featureByte op id x y) := by
  intro i hi
  change peek (featureBody m a op id x y) (bump (a+i)) = _
  unfold featureBody featureByte
  rw [featurePatch _ _ fit (by decide) hi,featurePatch _ _ fit (by decide) hi]
  have head : peek (featureStart m a op id) (bump (a+i)) = some (featureHeadByte op id i) :=
    featureStartBytes m fit op id i hi
  rw [head]
  simp only [Nat.reduceDiv,Nat.reduceAdd]
  split <;> first | rfl | (split <;> rfl)

theorem featureGetBytes (m : Ram) (fit : a+64 ≤ 2^64) :
    Bytes (featureStart m a 8 26) a 64 (featureByte 8 26 0 0) := by
  intro i hi
  rw [featureStartBytes m fit 8 26 i hi]
  unfold featureHeadByte featureByte
  repeat' split
  all_goals first | rfl | omega | simp [storedByte]

theorem featurePast {v : BitVec k} (fit : a+64 ≤ 2^64) (pos : i < 64 ∧ i+k/8 ≤ 64)
    (h : Frame (fun p => ¬ Window a 64 p) m n) :
    Frame (fun p => ¬ Window a 64 p) m (memStore n (bump (a+i)) v) := by
  have addr : (bump (a+i)).toNat = a+i := addr_nat (by omega)
  refine Frame.afterWrite _ _ _ h (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem featureStartFrame (m : Ram) (fit : a+64 ≤ 2^64) (op id : BitVec 8) :
    Frame (fun p => ¬ Window a 64 p) m (featureStart m a op id) := by
  unfold featureStart featureBase
  iterate 9
    refine featurePast fit (by decide) ?_
  exact featurePast (i := 0) fit (by decide) (Frame.refl _)

theorem featureBodyFrame (m : Ram) (fit : a+64 ≤ 2^64) (op id : BitVec 8) (x y : BitVec 32) :
    Frame (fun p => ¬ Window a 64 p) m (featureBody m a op id x y) :=
  featurePast fit (by decide) (featurePast fit (by decide) (featureStartFrame m fit op id))

end Kernel.Proofs.Direct.FlowCert
