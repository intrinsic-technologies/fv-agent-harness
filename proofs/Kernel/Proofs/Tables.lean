import Kernel.Proofs.Words

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Table where
  base : Addr
  count : Nat
  word : Nat → Addr

namespace Table

def region (t : Table) : PhysRange := ⟨t.base, 8*t.count⟩
def bounded (t : Table) : Prop := t.base.toNat + 8*t.count ≤ 2^64
def separate (a b : Table) : Prop := a.region.disjoint b.region

instance (t : Table) : Decidable t.bounded := by unfold bounded; infer_instance
instance (s t : Table) : Decidable (separate s t) := by
  unfold separate PhysRange.disjoint
  infer_instance

def install (m : Ram) (t : Table) : Ram := storeWords m t.base t.count t.word

def Holds (t : Table) (m : Ram) : Prop :=
  ∀ i, i < t.count → WordAt m (t.base + BitVec.ofNat 64 (8*i)) (t.word i)

def applyAll (m : Ram) (ts : List Table) : Ram := ts.foldl install m

variable {t u : Table} {m r : Ram} {ts : List Table}

theorem install_one (m : Ram) (a x : Addr) :
    ramWriteU64 m a x = install m ⟨a,1,fun _ => x⟩ := by
  change _ = storeWords m a (0+1) _
  rw [storeWords_succ, show a + BitVec.ofNat 64 (8*0) = a from BitVec.add_zero _]
  rfl

theorem install_offset (m : Ram) (a : Addr) (n off : Nat) (f : Nat → Addr)
    (idx : Nat → Nat) (h : ∀ i, idx i = off + 8*i) :
    Nat.fold n (fun i _ r => ramWriteU64 r (a + BitVec.ofNat 64 (idx i)) (f i)) m =
      install m ⟨a + BitVec.ofNat 64 off,n,f⟩ := by
  unfold install storeWords
  simp only [h,BitVec.ofNat_add,BitVec.add_assoc]

theorem range (ht : t.bounded) {i : Nat} (hi : i < t.count) {j : Nat} (hj : j < 8) :
    t.region.contains (t.base + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) := by
  unfold bounded at ht
  have h := addr_sum t.base (8*i) (by omega)
  unfold region PhysRange.contains
  rw [addr_sum _ _ (by omega)]
  dsimp only
  omega

theorem Holds.frame (h : t.Holds m) (ht : t.bounded) (hr : Frame t.region.contains m r) :
    t.Holds r := fun i hi => (h i hi).frame hr (fun _ hj => range ht hi hj)

theorem install_holds (m : Ram) (ht : t.bounded) : t.Holds (install m t) :=
  stored_word m _ _ _ ht

theorem separate.apart (h : separate t u) (hu : u.bounded) :
    Apart t.region.contains u.base (8*u.count) := by
  refine ⟨hu,?_⟩
  intro p hp
  unfold separate PhysRange.disjoint region at h
  unfold region PhysRange.contains at hp
  dsimp only at h hp
  omega

theorem holds_all (hb : ∀ t ∈ ts, t.bounded) (hp : ts.Pairwise separate)
    (m : Ram) (ht : t ∈ ts) : t.Holds (applyAll m ts) := by
  induction ts generalizing m with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨hsep,htail⟩ := List.pairwise_cons.mp hp
    have bu := hb u (.head _)
    have bs : ∀ v ∈ us, v.bounded := fun v hv => hb v (.tail _ hv)
    rcases List.mem_cons.mp ht with rfl | ht
    · apply (install_holds m bu).frame bu
      apply Frame.list
      intro v hv r
      exact Frame.table _ _ ((hsep v hv).apart (bs v hv))
    · exact ih bs htail (install m u) ht

theorem frame_all (m : Ram) {P : Addr → Prop} (sep : ∀ t ∈ ts, Apart P t.base (8*t.count)) :
    Frame P m (applyAll m ts) :=
  Frame.list m ts install fun t ht r => Frame.table r _ (sep t ht)

end Table
end Kernel.Proofs.Direct
