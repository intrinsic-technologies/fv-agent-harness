import Kernel.Proofs.PrepMapStack
import Kernel.Proofs.PrepMemoryChecks

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {m r : Ram} {i j : Nat}
variable {a : Addr} {b : ByteArray} {P : Addr → Prop}

def spanAddr (i : Nat) := bump (0x123ff30 + 8*i)
def sizeAddr (i : Nat) := bump (0x123ff80 + 4*i)
def fileSize (w : InitialWorld) (i : Nat) :=
  ((Loader.modules w)[i]?.getD ByteArray.empty).size

theorem span_nat (hi : i < 8) : (spanAddr i).toNat = 0x123ff30 + 8*i :=
  addr_nat (by omega)

theorem size_nat (hi : i < 4) : (sizeAddr i).toNat = 0x123ff80 + 4*i :=
  addr_nat (by omega)

theorem span_slot (hi : i < 4) : Slot (spanAddr (4+i)) := by
  unfold Slot
  rw [span_nat (by omega)]
  omega

theorem span_ea (i : Nat) :
    0x123fff0#64 + (bump i <<< 3) + 0xffffffffffffff40 = spanAddr i := by
  rw [scaled,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (8*i)),← BitVec.add_assoc]
  exact bump_add 0x123ff30 (8*i)

theorem module_ea (i : Nat) :
    0x123ff50#64 + bump (8*i) = spanAddr (4+i) := by
  change bump 0x123ff50 + bump (8*i) = bump _
  rw [bump_add,show 0x123ff50+8*i = 0x123ff30+8*(4+i) by omega]

theorem size_ea (i : Nat) :
    0x123fff0#64 + (bump i <<< 2) + 0xffffffffffffff90 = sizeAddr i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_assoc,
    BitVec.add_comm (bump i * BitVec.twoPow 64 2),← BitVec.add_assoc]
  change bump 0x123ff80 + (BitVec.ofNat 64 i * BitVec.ofNat 64 4) = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]
  exact bump_add _ _

theorem dword_frame (hf : Frame P m r) {n : Nat} (fit : n+4 < 2^64)
    (inside : ∀ p, Window n 4 p → P p) :
    memLoad r (bump n) 32 = memLoad m (bump n) 32 := by
  apply memLoad_congr
  intro k hk
  apply congrArg (fun v : Option UInt8 => v.getD 0)
  apply hf
  apply inside
  unfold bump Window
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem pair_frame (hf : Frame P m r) (hi : i < 8)
    (inside : ∀ p, Window (0x123ff30+8*i) 8 p → P p) {s : PhysRange}
    (stored : Stored m (spanAddr i) s) : Stored r (spanAddr i) s := by
  have base := dword_frame (n := 0x123ff30+8*i) hf (by omega)
    (fun p hp => inside p (by unfold Window at *; omega))
  have stop := dword_frame (n := 0x123ff30+8*i+4) hf (by omega)
    (fun p hp => inside p (by unfold Window at *; omega))
  have eq : spanAddr i + 4 = bump (0x123ff30+8*i+4) := bump_add _ _
  rw [← eq] at stop
  exact ⟨base.trans stored.lo,stop.trans stored.hi⟩

def unchanged (i : Nat) (p : Addr) : Prop :=
  ¬ Window 0x123fee0 16 p ∧ ¬ Window (0x123ff50+8*i) 8 p ∧ ¬ Window (0x123ff80+4*i) 4 p

structure Scanned (w : InitialWorld) (l : Loader) (i : Nat) (m : Ram) : Prop where
  spans : ∀ j, j < 4+i → Stored m (spanAddr j) (stackSpan l w j)
  lengths : ∀ j, j < 4 → memLoad m (sizeAddr j) 32 =
    if j < i then BitVec.ofNat 32 (fileSize w j) else 0

theorem Scanned.extend (h : Scanned w l i m) (hi : i < 4) (x : Module l w m i a b)
    (hf : Frame (unchanged i) m r)
    (pair : Stored r (spanAddr (4+i)) (normal ⟨a,b.size⟩))
    (len : memLoad r (sizeAddr i) 32 = BitVec.ofNat 32 b.size) :
    Scanned w l (i+1) r := by
  constructor
  · intro j hj
    by_cases eq : j = 4+i
    · rw [eq,stack_module x]
      exact pair
    apply pair_frame hf (by omega) _ (h.spans j (by omega))
    intro p hp
    unfold unchanged Window
    unfold Window at hp
    omega
  · intro j hj
    by_cases eq : j = i
    · subst j
      rw [ite_eq_left (Nat.lt_succ_self _),fileSize,x.file]
      exact len
    have keep : memLoad r (sizeAddr j) 32 = memLoad m (sizeAddr j) 32 := by
      apply dword_frame hf (by omega)
      intro p hp
      unfold unchanged Window
      unfold Window at hp
      omega
    rw [keep,h.lengths j hj]
    split <;> split <;> first | rfl | omega

theorem zero_pair (m : Ram) (a : Addr) :
    Stored (memStore m a (0#64)) a ⟨0,0⟩ := by
  constructor
  · apply BusMemory.ValueAt.ram _ rfl
    intro k hk
    change peek _ _ = some (storedByte (0#32) k)
    exact (memStore_getElem?_self_of_le m a (0#64) (by decide) k (by omega)).trans
      (by simp [storedByte])
  · apply BusMemory.ValueAt.ram _ rfl
    intro k hk
    change peek _ (a + BitVec.ofNat 64 4 + BitVec.ofNat 64 k) = some (storedByte (0#32) k)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (memStore_getElem?_self_of_le m a (0#64) (by decide) _ (by omega)).trans
      (by simp [storedByte])

theorem Scanned.empty (h : Scanned w l i m) (hi : i < 4) (x : Module l w m i a b)
    (zero : b.size = 0) :
    Scanned w l (i+1) (memStore m (spanAddr (4+i)) (0#64)) := by
  have slot := span_nat (i := 4+i) (by omega)
  have prev := h.lengths i hi
  rw [ite_eq_right (Nat.lt_irrefl _)] at prev
  apply h.extend hi x
  · refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro p hp lo up
    unfold unchanged Window at hp
    omega
  · rw [normal,ite_eq_left zero]
    exact zero_pair _ _
  · rw [read_past,prev,zero]
    · rfl
    · unfold Separate
      rw [size_nat hi]
      omega

def saveModule (m : Ram) (i : Nat) (a : Addr) (n : Nat) :=
  let call := memStore m 0x123fee8 (0x20aa67#64)
  let returned := saveSpan call 0x123fff0 (spanAddr (4+i)) ⟨a,n⟩
  memStore returned (sizeAddr i) (BitVec.ofNat 32 n)

theorem saveModule_frame (m : Ram) (hi : i < 4) (a : Addr) (n : Nat) :
    Frame (unchanged i) m (saveModule m i a n) := by
  have push : Frame (unchanged i) m (memStore m 0x123fee8 (0x20aa67#64)) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo up
    change 0x123fee8 ≤ p.toNat at lo
    change p.toNat < 0x123fef0 at up
    unfold unchanged Window at hp
    omega
  have slot := span_slot hi
  have fr := saveSpan_frame slot (memStore m 0x123fee8 (0x20aa67#64)) 0x123fff0 ⟨a,n⟩
  have bound := size_nat hi
  refine Frame.afterWrite _ _ _ (push.trans (fr.mono ?_)) (by omega) ?_
  · intro p hp
    unfold Untouched Window
    rw [span_nat (by omega)]
    unfold unchanged Window at hp
    omega
  · intro p hp lo up
    unfold unchanged Window at hp
    omega

theorem Scanned.save (h : Scanned w l i m) (hi : i < 4) (x : Module l w m i a b)
    (pos : 0 < b.size) : Scanned w l (i+1) (saveModule m i a b.size) := by
  apply h.extend hi x (saveModule_frame _ hi _ _)
  · rw [normal,ite_eq_right (Nat.ne_of_gt pos)]
    have bound := size_nat hi
    have fr : Frame (Window (0x123ff30+8*(4+i)) 8)
        (saveSpan (memStore m 0x123fee8 (0x20aa67#64)) 0x123fff0 (spanAddr (4+i)) ⟨a,b.size⟩)
        (saveModule m i a b.size) := by
      refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
      intro p hp lo up
      unfold Window at hp
      omega
    exact pair_frame fr (by omega) (fun _ hp => hp) (saveSpan_stored (span_slot hi) _ _ _)
  · exact read_back _ _ _ (by decide) (by decide)

end Kernel.Proofs.Direct.PrepMemory
