import Kernel.Proofs.DmaRunWrites

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}
  {A B : Nat → Prop} {c : DmaCause}

def TaggedWrites (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (c : DmaCause) (A : Nat → Prop) : Prop :=
  ∃ ws, t.journal = s.journal ++ ws ∧ ∀ w ∈ ws, w.cause = c ∧ A w.addr.toNat

theorem Burst.tagged {xs : List Nat} (h : Burst s t c xs)
    (inside : ∀ a ∈ xs, A a) : TaggedWrites s t c A := by
  obtain ⟨ws,eq,addresses,tag⟩ := h
  refine ⟨ws,eq,fun w hw => ⟨tag w hw,inside _ ?_⟩⟩
  rw [← addresses]
  exact List.mem_map_of_mem hw

namespace TaggedWrites

theorem writes (h : TaggedWrites s t c A) : WritesIn s t A := by
  obtain ⟨ws,eq,log⟩ := h
  exact ⟨ws,eq,fun w hw => (log w hw).2⟩

theorem refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : TaggedWrites s s c A :=
  ⟨[],(List.append_nil _).symm,by simp⟩

theorem trans (h : TaggedWrites s t c A) (g : TaggedWrites t u c A) :
    TaggedWrites s u c A := by
  obtain ⟨xs,hx,ax⟩ := h
  obtain ⟨ys,hy,ay⟩ := g
  refine ⟨xs ++ ys,by rw [hy,hx,List.append_assoc],?_⟩
  exact fun w hw => (List.mem_append.mp hw).elim (ax w) (ay w)

theorem mono (h : TaggedWrites s t c A) (imp : ∀ a, A a → B a) : TaggedWrites s t c B := by
  obtain ⟨xs,hx,ax⟩ := h
  exact ⟨xs,hx,fun w hw => ⟨(ax w hw).1,imp _ (ax w hw).2⟩⟩

theorem byte (h : TaggedWrites s t c A) {a : Nat} (v : UInt8)
    (lt : a < 2^64) (ok : A a) : TaggedWrites s (putByte t a v c) c A := by
  dsimp only [putByte]
  split
  · apply h.trans
    refine ⟨[⟨c,BitVec.ofNat 64 a,v⟩],?_,?_⟩
    · simp only [Kernel.Proofs.Checked.Ena.Step.journal,List.reverse_cons]
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      refine ⟨rfl,?_⟩
      change A (BitVec.ofNat 64 a).toNat
      rw [addr_nat lt]
      exact ok
  · exact h

private theorem block (h : TaggedWrites s t c A) {a n : Nat} (v : Nat → UInt8)
    (bound : a + n ≤ 2^64) (ok : ∀ i < n, A (a+i)) :
    TaggedWrites s ((List.range n).foldl (fun y i => putByte y (a+i) (v i) c) t) c A := by
  apply List.foldlRecOn (motive := fun y => TaggedWrites s y c A) _ _ h
  intro y prev i hi
  have small := List.mem_range.mp hi
  exact prev.byte _ (by omega) (ok i small)

theorem field (h : TaggedWrites s t c A) {a n : Nat} (v : Nat)
    (bound : a + n ≤ 2^64) (ok : ∀ i < n, A (a+i)) :
    TaggedWrites s (putField t a n v c) c A :=
  h.block (fun i => (v >>> (8 * i)).toUInt8) bound ok

theorem bytes (h : TaggedWrites s t c A) {a : Nat} (v : ByteArray)
    (bound : a + v.size ≤ 2^64) (ok : ∀ i < v.size, A (a+i)) :
    TaggedWrites s (putBytes t a v c) c A :=
  h.block (fun i => v[i]!) bound ok

theorem branch {p : Prop} [Decidable p] (h : TaggedWrites s t c A) (g : TaggedWrites s u c A) :
    TaggedWrites s (if p then t else u) c A := by split <;> assumption

theorem ctrl (h : TaggedWrites s t c A) (x : ControllerState) :
    TaggedWrites s (withCtrl t x) c A := h

theorem queue (h : TaggedWrites s t c A) (tx : Bool) (q : IoQueue) :
    TaggedWrites s (withQueue t tx q) c A := h

end TaggedWrites

end Kernel.Proofs.Direct.DmaRun
