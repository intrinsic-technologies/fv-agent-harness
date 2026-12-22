import Kernel.Proofs.ProcessFilePoolInode

namespace Kernel.Proofs.Direct.ProcessFilePool.Accounting
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open Kernel.Proofs.KernelObjects.FdPipe.Linked
open SlotModel.FsRecovery.Close
open SlotModel.FsRecovery.Inode (output)
open Direct.FsRecovery.Inode (Effects saved)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m n r : Ram} {i u words : Nat} {s bp bx : Addr} {d : Prop}

structure Debit (m n : Ram) (u : Nat) (d : Prop) : Prop where
  dec : d → inoRefs n u = inoRefs m u - 1
  same : ¬ d → inoRefs n u = inoRefs m u
  ident : ¬ d ∨ u = 0 ∨ inoRefs n u ≠ 0 ∨ inoId n u ≠ 0 → inoId n u = inoId m u

theorem Debit.none (unchanged : Same m n u) (no : ¬ d) : Debit m n u d :=
  ⟨fun yes => (no yes).elim,fun _ => unchanged.1,fun _ => unchanged.2⟩

theorem Debit.before (h : Debit n r u d) (fr : Same m n u) : Debit m r u d := by
  refine ⟨fun yes => ?_,fun no => (h.same no).trans fr.1,fun ok => (h.ident ok).trans fr.2⟩
  rw [h.dec yes,fr.1]

theorem Debit.after (h : Debit m n u d) (fr : Same n r u) : Debit m r u d := by
  refine ⟨fun yes => fr.1.trans (h.dec yes),fun no => fr.1.trans (h.same no),?_⟩
  intro ok
  rw [fr.1,fr.2] at ok
  exact fr.2.trans (h.ident ok)

theorem Debit.congr {c : Prop} (h : Debit m n u d) (eq : c ↔ d) : Debit m n u c := by
  rw [propext eq]
  exact h

theorem decrementAt (hu : u < 256) (hi : i < 256) (m : Ram) :
    inoId (decInode m i) u = inoId m u ∧
    inoRefs (decInode m i) u = if u = i then inoRefs m u - 1 else inoRefs m u := by
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds hu
  have atU : (inodeAddr u + 32).toNat = (inodeAddr u).toNat + 32 := fieldAddr_toNat hu (c := 32) (by decide)
  have atI := refsOffset hi
  by_cases eq : u = i
  · subst u
    have addr : inodeRefs i = inodeAddr i + 32 := BitVec.eq_of_toNat_eq (atI.trans atU.symm)
    rw [ite_eq_left rfl]
    unfold inoId inoRefs decInode
    rw [addr]
    constructor
    · exact load_apart _ (by omega) (by omega) (by omega)
    exact memLoad_memStore_same _ _ _ (by decide) (by decide)
  have := inodeAddr_apart hu hi eq
  rw [ite_eq_right eq]
  unfold inoId inoRefs decInode
  constructor <;> exact load_apart _ (by omega) (by omega) (by omega)

theorem inodeCall (hu : u < 256) (hi : i < 256) (room : Room s 16)
    (dest : Addr)
    (effect : Effects words i (saved (decInode m i) s dest) (s-8) bp n)
    (ram : n = output (saved (decInode m i) s dest) (s-8) bp i) :
    Debit m n u (u = i) := by
  obtain ⟨count,kept⟩ := afterPut hu hi ((Room.next (n := 8) room).inode (by decide)) effect ram
  have pushed := Same.save hu (room.inode (by decide)) (decInode m i) dest
  obtain ⟨gen,refs⟩ := decrementAt hu hi m
  rw [pushed.1,refs] at count
  exact ⟨fun yes => count.trans (ite_eq_left yes),fun no => count.trans (ite_eq_right no),
    fun ok => (kept ok).trans (pushed.2.trans gen)⟩

theorem released {v o : BitVec 32} (hu : u < 256) (h : Released m s bp v o words n)
    (room : Room s 16) : Debit m n u ((v = 1 ∨ v = 2) ∧ o.toNat = u) := by
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    apply Debit.none (Same.off hu f (.inl (by omega)))
    rcases which with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rintro ⟨kind,_⟩ <;> exact absurd kind (by decide)
  | inode tag hi ram effect =>
    apply (inodeCall (m := m) hu hi room 0x202274 effect ram).congr
    exact ⟨fun h => h.2.symm,fun eq => ⟨tag,eq.symm⟩⟩

theorem put {j : Fin 128} (hu : u < 256) (h : PutEffect m s bp bx j words n)
    (room : Room s 40) :
    Debit m n u ((openFile m j).refs = 1 ∧
      ((openFile m j).kind = 1 ∨ (openFile m j).kind = 2) ∧ (openFile m j).obj = u) := by
  have step : Same m (decremented m j) u := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact Same.off hu (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ more ram =>
    rw [ram]
    exact Debit.none step fun yes => more (BitVec.eq_of_toNat_eq yes.1)
  | last one mid rel ram =>
    rw [ram]
    have push : Same (decremented m j) (pushed m s bp bx j) u := by
      have := room.three (by decide)
      unfold Room at room
      exact Same.off hu (save3_frame (s := s) (n := 40) room (by decide) _ _ _ _) (.inr (by omega))
    have clear : Same mid (untag mid j) u := by
      have := fileField_toNat (i := j.val) (off := 4) (by omega)
      exact Same.off hu (untag_frame mid j) (.inl (by omega))
    apply (((released hu rel room.after3).before (step.trans push)).after clear).congr
    change ((refs m j).toNat = 1 ∧ ((tag m j).toNat = 1 ∨ (tag m j).toNat = 2) ∧
      (obj m j).toNat = u) ↔ _
    rw [one]
    constructor
    · rintro ⟨_,(tag | tag),obj⟩
      · exact ⟨.inl (BitVec.eq_of_toNat_eq tag),obj⟩
      exact ⟨.inr (BitVec.eq_of_toNat_eq tag),obj⟩
    rintro ⟨(tag | tag),obj⟩
    · exact ⟨rfl,.inl (by rw [tag]; rfl),obj⟩
    exact ⟨rfl,.inr (by rw [tag]; rfl),obj⟩

end Kernel.Proofs.Direct.ProcessFilePool.Accounting
