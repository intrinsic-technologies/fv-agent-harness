import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.PrepRamEncoded

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def source (v : Fin 32) := BitVec.ofNat 64 (0x20c2a8 + 8 * v.val)
def dest (v : Fin 32) := BitVec.ofNat 64 (0x1201000 + 16 * v.val)
def page (p : Addr) := 0x1201000 ≤ p.toNat ∧ p.toNat < 0x1202000
def written (p : Addr) := 0x1201000 ≤ p.toNat ∧ p.toNat < 0x1201200

def staged (v : Fin 32) : Addr × Addr :=
  encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) 8 (if v.val == 1 then 1 else 0)

def words (v : Fin 32) : Addr × Addr :=
  encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) 8 (if v.val == 1 then 1 else if v.val == 2 then 2 else 0)

def put (v : Fin 32) (m : Ram) : Ram :=
  memStore (memStore m (dest v) (staged v).1) (dest v + 8) (staged v).2

def finish (m : Ram) : Ram := memStore m 0x1201024 (2#8)

def Entry (m : Ram) (v : Fin 32) (pair : Addr × Addr) : Prop :=
  WordAt m (dest v) pair.1 ∧ WordAt m (dest v + 8) pair.2

def Padding (m : Ram) : Prop :=
  ∀ p : Addr, 0x1201200 ≤ p.toNat → p.toNat < 0x1202000 → peek m p = some 0

structure Filled (n : Nat) (m : Ram) : Prop where
  entry : ∀ v : Fin 32, v.val < n → Entry m v (staged v)
  padding : Padding m

structure Complete (m : Ram) : Prop where
  entry : ∀ v : Fin 32, Entry m v (words v)
  padding : Padding m

variable {m r : Ram} {v : Fin 32} {n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem source_nat (v : Fin 32) : (source v).toNat = 0x20c2a8 + 8 * v.val :=
  addr_nat (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem dest_nat (v : Fin 32) : (dest v).toNat = 0x1201000 + 16 * v.val :=
  addr_nat (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem upper_nat (v : Fin 32) : (dest v + 8).toNat = 0x1201008 + 16 * v.val := by
  have := dest_nat v
  change (dest v + BitVec.ofNat 64 8).toNat = _
  rw [addr_sum (dest v) 8 (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem source_bytes : ∀ v : Fin 32, ∀ j : Fin 8,
    pinnedByte (0xd2a8 + (8 * v.val + j.val)) = octet (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) j.val := by
  decide +kernel

theorem source_word (h : Immutable m) (v : Fin 32) :
    WordAt m (source v) (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) := by
  intro j hj
  have src := peek_window (r := m) (a := 0x20c2a8) (n := 256) (by decide) (by decide)
    (fun p lo hi => h p (.inr (by unfold inRO; omega))) (8 * v.val + j) (by omega)
  have eq : source v + BitVec.ofNat 64 j = 0x20c2a8#64 + BitVec.ofNat 64 (8 * v.val + j) := by
    unfold source
    rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [eq]
  rw [ofFile_fixed (0xd2a8 + (8 * v.val + j)) (by unfold configurable filterOffset; omega)] at src
  exact src.trans (congrArg some (source_bytes v ⟨j,hj⟩))

omit [Kernel.Proofs.NetworkConfig] in
theorem Entry.frame {pair : Addr × Addr} {P : Addr → Prop} (h : Entry m v pair)
    (f : Frame P m r) (sub : ∀ p : Addr, (dest v).toNat ≤ p.toNat → p.toNat < (dest v).toNat + 16 → P p) :
    Entry r v pair := by
  have lo := dest_nat v
  have hi := upper_nat v
  refine ⟨h.1.frame f ?_,h.2.frame f ?_⟩ <;> intro j hj <;>
    apply sub <;> rw [addr_sum _ _ (by omega)] <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Complete.frame (h : Complete m) (f : Frame page m r) : Complete r := by
  constructor
  · intro i
    apply (h.entry i).frame f
    have := dest_nat i
    intro p lo endp
    unfold page
    omega
  · intro p lo hi
    exact (f p ⟨by omega,hi⟩).trans (h.padding p lo hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem put_frame (v : Fin 32) (m : Ram) :
    Frame (fun p => ¬ written p) m (put v m) := by
  have lo := dest_nat v
  have hi := upper_nat v
  unfold put
  refine Frame.trans (PrepRam.store_frame _ _ _ ?_) (PrepRam.store_frame _ _ _ ?_)
  all_goals
    change Apart _ _ 8
    refine ⟨by omega,fun p hp => ?_⟩
    unfold written at hp
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem put_entry (v : Fin 32) (m : Ram) : Entry (put v m) v (staged v) := by
  have lo := dest_nat v
  have hi := upper_nat v
  have first : WordAt (memStore m (dest v) (staged v).1) (dest v) (staged v).1 :=
    memStore_getElem?_self m (dest v) (staged v).1 (by decide)
  have f := PrepRam.store_frame (memStore m (dest v) (staged v).1) (dest v + 8) (staged v).2
    (show Apart (fun p => p.toNat < (dest v + 8).toNat) (dest v + 8) 8 from
      ⟨by omega,fun _ h => .inl h⟩)
  refine ⟨first.frame f ?_,memStore_getElem?_self (memStore m (dest v) (staged v).1)
    (dest v + 8) (staged v).2 (by decide)⟩
  intro j hj
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Filled.next (h : Filled v.val m) : Filled (v.val + 1) (put v m) := by
  have lo := dest_nat v
  have hi := upper_nat v
  constructor
  · intro i lt
    by_cases eq : i = v
    · subst i
      exact put_entry _ _
    have earlier : i.val < v.val := by omega
    have f : Frame (fun p => p.toNat < (dest v).toNat) m (put v m) := by
      unfold put
      refine Frame.trans (PrepRam.store_frame _ _ _ ?_) (PrepRam.store_frame _ _ _ ?_)
      all_goals
        change Apart _ _ 8
        exact ⟨by omega,fun _ h => .inl (by omega)⟩
    apply (h.entry i earlier).frame f
    have := dest_nat i
    intro p low high
    omega
  · intro p low high
    exact (put_frame v m p (by unfold written; omega)).trans (h.padding p low high)

omit [Kernel.Proofs.NetworkConfig] in
theorem finish_frame (m : Ram) :
    Frame (fun p => p ≠ 0x1201024) m (finish m) := by
  intro p hp
  apply memStore_getElem?_of_ne
  intro j hj
  have : j = 0 := by omega
  subst j
  exact Ne.symm hp

omit [Kernel.Proofs.NetworkConfig] in
theorem patch_nmi (h : WordAt m 0x1201020 0x00208e0000087290) :
    WordAt (finish m) 0x1201020 0x00208e0200087290 := by
  intro j hj
  by_cases eq : j = 4
  · subst j
    exact memStore_getElem?_self m 0x1201024 (2#8) (by decide) 0 (by decide)
  have diff : (0x1201020#64 + BitVec.ofNat 64 j) ≠ 0x1201024 := by
    intro he
    have e := congrArg BitVec.toNat he
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)] at e
    simp only [BitVec.reduceToNat] at e
    omega
  have same : ∀ i : Fin 8, i.val ≠ 4 →
      octet 0x00208e0000087290 i.val = octet 0x00208e0200087290 i.val := by decide
  exact (finish_frame m _ diff).trans ((h _ hj).trans (congrArg some (same ⟨j,hj⟩ eq)))

omit [Kernel.Proofs.NetworkConfig] in
theorem Filled.complete (h : Filled 32 m) : Complete (finish m) := by
  constructor
  · intro i
    have at_i := h.entry i i.isLt
    by_cases eq : i = 2
    · subst i
      refine ⟨patch_nmi at_i.1,at_i.2.frame (finish_frame m) ?_⟩
      intro j hj diff
      change 0x1201028#64 + BitVec.ofNat 64 j = 0x1201024 at diff
      have e := congrArg BitVec.toNat diff
      rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)] at e
      simp only [BitVec.reduceToNat] at e
      omega
    · have ne : i.val ≠ 2 := fun e => eq (Fin.ext e)
      have same : words i = staged i := by simp [words,staged,ne]
      rw [same]
      apply at_i.frame (finish_frame m)
      have := dest_nat i
      intro p lo hi hp
      subst p
      change (dest i).toNat ≤ 0x1201024 at lo
      change 0x1201024 < (dest i).toNat + 16 at hi
      omega
  · intro p lo hi
    exact (finish_frame m p (by intro e; subst p; exact absurd lo (by decide))).trans (h.padding p lo hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem Complete.installed (h : Complete m) (early : Installed true m)
    (ist : WordAt m 0x120202c 0x1209000) : Installed false m :=
  ⟨early.cs,early.ss,(h.entry 2).1,(h.entry 2).2,fun _ => ist⟩

end Kernel.Proofs.Direct.PrepNmi.Idt
