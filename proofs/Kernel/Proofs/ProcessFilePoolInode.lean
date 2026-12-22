import Kernel.Proofs.ProcessFilesRelease
import Kernel.Proofs.ProcessRunDrop

namespace Kernel.Proofs.Direct.ProcessFilePool.Accounting
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe.Linked (load_apart)
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelTables.RuntimeInode.Release (unmark)
open Kernel.Proofs.SymbolRegions
open Direct.FsRecovery.Inode (Stack Effects saved saved_frame saved_high)
open SlotModel.FsRecovery.Inode (output walk clearEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n r : Ram} {i u : Nat} {s bp : Addr} {words : Nat}

private theorem clearRefs (hi : i < 256) (m : Ram) :
    inoRefs (clearSlot m i) i = inoRefs m i := by
  have := inodeAddr_bounds hi
  have off8 : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 := fieldAddr_toNat hi (c := 8) (by decide)
  have off16 : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 := fieldAddr_toNat hi (c := 16) (by decide)
  have off32 : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 := fieldAddr_toNat hi (c := 32) (by decide)
  have off40 : (inodeAddr i + 40).toNat = (inodeAddr i).toNat + 40 := fieldAddr_toNat hi (c := 40) (by decide)
  unfold inoRefs clearSlot
  rw [load_apart _ (by omega) (by omega) (by omega),
    load_apart _ (by omega) (by omega) (by omega),
    load_apart _ (by omega) (by omega) (by omega),
    load_apart _ (by omega) (by omega) (by omega)]

private theorem unmarkRefs (hi : i < 256) (m : Ram) (v : BitVec 32) :
    inoRefs (unmark m (v.toNat-1)) i = inoRefs m i := by
  have := inodeAddr_bounds hi
  have off32 : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 := fieldAddr_toNat hi (c := 32) (by decide)
  have := v.isLt
  have loc : (bitmapAddr ((v.toNat-1)/64)).toNat =
      0x429300 + 8*((v.toNat-1)/64) := by
    unfold bitmapAddr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold inoRefs unmark
  exact load_apart _ (by omega) (by omega) (by omega)

private theorem walkRefs (hi : i < 256) (m : Ram) (k : Nat) (lim : k ≤ 2048) :
    inoRefs (walk m i k) i = inoRefs m i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := inodeAddr_bounds hi
    have off32 : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 := fieldAddr_toNat hi (c := 32) (by decide)
    have := blkAddr_bounds hi (show k < 2048 by omega)
    rw [walk,← ih (by omega)]
    simp only [clearEntry]
    split
    · rfl
    refine Eq.trans ?_ (unmarkRefs hi (walk m i k) (inoBlk (walk m i k) i k))
    unfold inoRefs
    exact load_apart _ (by omega) (by omega) (by omega)

def Same (m n : Ram) (u : Nat) : Prop :=
  inoRefs n u = inoRefs m u ∧ inoId n u = inoId m u

theorem Same.slot (hu : u < 256) (fr : Frame (Window (inodeAddr u).toNat 8296) m n) :
    Same m n u := by
  have := inodeAddr_bounds hu
  have off32 : (inodeAddr u + 32).toNat = (inodeAddr u).toNat + 32 := fieldAddr_toNat hu (c := 32) (by decide)
  constructor
  · unfold inoRefs
    apply fr.load
    exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  unfold inoId
  apply fr.load
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

theorem Same.off {a len : Nat} (hu : u < 256) (fr : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x4292e0 ≤ a) : Same m n u := by
  have := inodeAddr_bounds hu
  apply Same.slot hu
  intro p hp
  apply fr.outside
  simp only [outside_cons,outside_nil]
  unfold Window at hp
  omega

theorem Same.save (hu : u < 256) (st : Stack s) (m : Ram) (v : Addr) :
    Same m (saved m s v) u := by
  have := st.prev
  unfold Stack at st
  exact Same.off hu (saved_frame st m v) (.inr (by omega))

theorem Same.trans (a : Same m n u) (b : Same n r u) : Same m r u :=
  ⟨b.1.trans a.1,b.2.trans a.2⟩

theorem afterPut (hu : u < 256) (hi : i < 256) (st : Stack s)
    (effect : Effects words i m s bp n) (ram : n = output m s bp i) :
    inoRefs n u = inoRefs m u ∧
    (u ≠ i ∨ u = 0 ∨ inoRefs n u ≠ 0 ∨ inoId n u ≠ 0 → inoId n u = inoId m u) := by
  have before := Same.save hu st m bp
  by_cases same : i = u
  · subst u
    simp only [output] at ram
    split at ram
    · rename_i ready
      rw [ram,clearRefs hi,walkRefs hi _ _ (Nat.le_refl _),ProcessFiles.clearGeneration hi]
      refine ⟨before.1,?_⟩
      rintro (diff | zero | refs | live)
      · exact (diff rfl).elim
      · exact (ready.1 zero).elim
      · exact (refs ready.2.2.2).elim
      exact (live rfl).elim
    rw [ram]
    exact ⟨before.1,fun _ => before.2⟩
  have other : Same m n u := by
    apply Same.slot hu
    intro p hp
    have := inodeAddr_bounds hu
    have := inodeAddr_apart hi hu same
    have := st.prev
    unfold Stack at st
    unfold Window at hp
    apply ((saved_frame st m bp).trans_append effect.writes).outside
    simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
    omega
  exact ⟨other.1,fun _ => other.2⟩

end Kernel.Proofs.Direct.ProcessFilePool.Accounting
