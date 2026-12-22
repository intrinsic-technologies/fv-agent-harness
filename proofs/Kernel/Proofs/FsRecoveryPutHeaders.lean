import Kernel.Proofs.FsRecoveryPutPrepare

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable {m n l r : Ram} {words off : Nat} {s bp bx : Addr} {j : Fin 128} {p q : Fin 16}

def SameEnds (m n : Ram) (p : Fin 16) :=
  ∀ k, k ≤ 8 → count n p k = count m p k

theorem SameEnds.trans (a : SameEnds m n p) (b : SameEnds n l p) : SameEnds m l p :=
  fun k hk => (b k hk).trans (a k hk)

theorem SameEnds.fields (h : SameEnds m n p) :
    (pipeHeader n p).used = (pipeHeader m p).used ∧
    (pipeHeader n p).readers = (pipeHeader m p).readers ∧
    (pipeHeader n p).writers = (pipeHeader m p).writers :=
  ⟨congrArg BitVec.toNat (h 0 (by decide)),congrArg BitVec.toNat (h 4 (by decide)),
    congrArg BitVec.toNat (h 8 (by decide))⟩

theorem dec_ends (m : Ram) (j : Fin 128) (p : Fin 16) : SameEnds m (decremented m j) p := by
  intro k hk
  have := fileField_toNat (i := j.val) (off := 0) (by omega)
  have := pipeField_toNat (i := p.val) (off := k) (by omega)
  exact load_apart _ (by omega) (by omega) (by omega)

theorem push_ends (m : Ram) (st : Room s 40) (bp bx : Addr) (j : Fin 128) (p : Fin 16) :
    SameEnds m (pushed m s bp bx j) p := by
  apply (dec_ends m j p).trans
  intro k hk
  have := pipeField_toNat (i := p.val) (off := k) (by omega)
  exact save3_load st (by decide) (by omega)

theorem untag_ends (m : Ram) (j : Fin 128) (p : Fin 16) : SameEnds m (untag m j) p := by
  intro k hk
  have := fileField_toNat (i := j.val) (off := 4) (by omega)
  have := pipeField_toNat (i := p.val) (off := k) (by omega)
  exact load_apart _ (by omega) (by omega) (by omega)

theorem high_ends {ws : List Prelude.MemoryRegion} (h : RamWriteFrame m n ws)
    (high : ∀ w ∈ ws, 0x222ae0 ≤ w.start) (p : Fin 16) : SameEnds m n p := by
  intro k hk
  have := pipeField_toNat (i := p.val) (off := k) (by omega)
  exact h.load_below (by decide : 0x222ae0 ≤ 2^64) high (by omega)

theorem inode_ends {i : Nat} (hi : i < 256) (st : Room s 16)
    (e : Direct.FsRecovery.Inode.Effects words i (inodeEntry m s i) (s-8) bp n)
    (p : Fin 16) : SameEnds m n p := by
  apply high_ends (inode_frame hi st e) _ p
  have := (st.inode (by decide)).prev
  have := ((Room.next (n := 8) st).inode (by decide)).prev
  have := KernelObjects.Ramfs.inodeAddr_bounds hi
  have := refsOffset hi
  unfold Room at st
  simp only [inodeWrites,List.mem_cons,List.mem_nil_iff,or_false]
  rintro w (rfl|rfl|rfl|rfl|rfl) <;> simp only [SymbolRegions.blkBitmapRegion] <;> omega

theorem pipe_other (m : Ram) (ne : p ≠ q) (ho : off = 4 ∨ off = 8) :
    SameEnds m (pipeMemory m q.val off) p := by
  intro k hk
  have diff : p.val ≠ q.val := fun e => ne (Fin.ext e)
  have := pipeField_toNat (i := p.val) (off := k) (by omega)
  apply (pipe_frame m q.isLt ho).memLoad_eq
  refine ⟨by omega,?_⟩
  simp only [pipeWrites,List.mem_singleton]
  rintro w rfl
  dsimp only
  omega

structure Reduced (m n : Ram) (p : Fin 16) (off : Nat) : Prop where
  changed : count n p off = count m p off - 1
  same : count n p (12-off) = count m p (12-off)
  used : count n p 0 = if emptyAfter m p off then 0 else count m p 0

theorem Reduced.transport (h : Reduced l r p off) (ho : off = 4 ∨ off = 8)
    (before : SameEnds m l p) (after : SameEnds r n p) : Reduced m n p off := by
  have e : emptyAfter l p off ↔ emptyAfter m p off := by
    rw [emptyAfter,emptyAfter,before off (by omega),before (12-off) (by omega)]
  constructor
  · rw [after off (by omega),h.changed,before off (by omega)]
  · rw [after (12-off) (by omega),h.same,before (12-off) (by omega)]
  · simp only [after 0 (by decide),h.used,e,before 0 (by decide)]

theorem reset_count (m : Ram) (p : Fin 16) (ho : off = 4 ∨ off = 8) :
    count (reset m p) p off = count m p off := by
  have := pipeField_toNat (i := p.val) (off := 0) (by omega)
  have := pipeField_toNat (i := p.val) (off := 12) (by omega)
  have := pipeField_toNat (i := p.val) (off := off) (by omega)
  unfold reset count
  rw [load_apart _ (by omega) (by omega) (by omega),load_apart _ (by omega) (by omega) (by omega)]

theorem reset_used (m : Ram) (p : Fin 16) : count (reset m p) p 0 = 0 := by
  have := pipeField_toNat (i := p.val) (off := 0) (by omega)
  have := pipeField_toNat (i := p.val) (off := 12) (by omega)
  unfold reset count
  rw [load_apart _ (by omega) (by omega) (by omega)]
  exact memLoad_memStore_same _ _ _ (by decide) (by decide)

theorem pipe_reduced (m : Ram) (p : Fin 16) (ho : off = 4 ∨ off = 8) :
    Reduced m (pipeMemory m p off) p off := by
  have updated : count (reduce m p off) p off = count m p off - 1 :=
    memLoad_memStore_same _ _ _ (by decide) (by decide)
  have same := other_count m p.isLt off ho
  have used : count (reduce m p off) p 0 = count m p 0 := by
    have := pipeField_toNat (i := p.val) (off := 0) (by omega)
    have := pipeField_toNat (i := p.val) (off := off) (by omega)
    exact load_apart _ (by omega) (by omega) (by omega)
  simp only [pipeMemory]
  split
  next empty =>
    exact ⟨(reset_count _ p ho).trans updated,
      (reset_count _ p (off := 12-off) (by omega)).trans same,
      (reset_used _ _).trans (ite_eq_left empty).symm⟩
  next busy => exact ⟨updated,same,used.trans (ite_eq_right busy).symm⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
