import Kernel.Proofs.FsRecoveryInodeScan
import Kernel.Proofs.FsRecoveryInodeEntry

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m n : Ram} {i words : Nat} {s bp : Addr}

theorem saved_frame (st : Stack s) (m : Ram) (bp : Addr) :
    RamWriteFrame m (saved m s bp) [⟨(s-8).toNat,8⟩] := by
  have := st.prev
  unfold Stack at st
  exact (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by dsimp only; omega))

theorem saved_high (st : Stack s) :
    ∀ r ∈ ([⟨(s-8).toNat,8⟩] : List Prelude.MemoryRegion), 0x629300 ≤ r.start := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  have := st.prev
  unfold Stack at st
  dsimp only
  omega

theorem saved_scan (hi : i < 256) (hw : words ≤ 0x40000) (st : Stack s)
    (inv : RamfsInv words m) (bp : Addr) :
    Scan words m i 0 (saved m s bp) (saved m s bp) := by
  have h := inv.frame_high (saved_frame st m bp) (saved_high st)
  have := st.prev
  unfold Stack at st
  exact Scan.init hw hi h (s-8) bp (by omega) (by omega) rfl

theorem header_frame (hi : i < 256) (m : Ram) :
    RamWriteFrame m (clearSlot m i) [⟨(inodeAddr i).toNat,104⟩] := by
  have b := inodeAddr_bounds hi
  have sz : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 := fieldAddr_toNat hi (c := 8) (by decide)
  have md : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 := fieldAddr_toNat hi (c := 16) (by decide)
  have nm : (inodeAddr i + 40).toNat = (inodeAddr i).toNat + 40 := fieldAddr_toNat hi (c := 40) (by decide)
  refine ((((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_).memStore _ ?_).memStore _ ?_ <;>
    exact inRegions_head (by dsimp only; omega)

def Ready (m : Ram) (i : Nat) : Prop :=
  i ≠ 0 ∧ inoId m i ≠ 0 ∧ inoNlink m i = 0 ∧ inoRefs m i = 0

structure Effects (words i : Nat) (m : Ram) (s bp : Addr) (n : Ram) : Prop where
  writes : RamWriteFrame (saved m s bp) n [⟨(inodeAddr i).toNat,8296⟩,blkBitmapRegion]
  inv : RamfsInv words n
  secret : ∀ nk ksz, SecretInv nk ksz m → SecretInv nk ksz n
  intact : ¬ Ready (saved m s bp) i → n = saved m s bp
  release : Ready (saved m s bp) i → ReleasedBits words m n i

theorem intact (st : Stack s) (inv : RamfsInv words m) (stop : ¬ Ready (saved m s bp) i) :
    Effects words i m s bp (saved m s bp) := by
  have f := saved_frame st m bp
  exact ⟨.refl _ _, inv.frame_high f (saved_high st),
    fun _ _ h => h.frame_high f (saved_high st), fun _ => rfl, fun h => (stop h).elim⟩

theorem released (hi : i < 256) (hw : words ≤ 0x40000) (st : Stack s)
    (ready : Ready (saved m s bp) i) (scan : Scan words m i 2048 (saved m s bp) n) :
    Effects words i m s bp (clearSlot n i) := by
  refine ⟨scan.toFreed.clear_frame hi,scan.toFreed.clear_inv hi,?_,
    fun h => (h ready).elim,fun _ => scan.finish hw hi (header_frame hi n)⟩
  intro nk ksz secret
  have sec := secret.frame_high (saved_frame st m bp) (saved_high st)
  refine scan.toFreed.clear_secret hi ?_ sec
  have pos := ready.1
  have links := ready.2.2.1
  have ne₁ : i ≠ 1 := by
    rintro rfl
    rw [sec.dir_nlink] at links
    contradiction
  have ne₂ : i ≠ 2 := by
    rintro rfl
    rw [sec.key_nlink] at links
    contradiction
  omega

theorem Effects.linked (h : Effects words i m s bp n) (hi : i < 256) (st : Stack s)
    (links : inoNlink m i ≠ 0) : n = saved m s bp := by
  apply h.intact
  intro ready
  apply links
  have b := inodeAddr_bounds hi
  have a : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 := fieldAddr_toNat hi (c := 28) (by decide)
  have eq : inoNlink (saved m s bp) i = inoNlink m i :=
    (saved_frame st m bp).load_below (by decide : 0x629300 ≤ 2^64) (saved_high st) (by omega)
  exact eq.symm.trans ready.2.2.1

def Fixed (s a : Addr) : Prop :=
  (a.toNat < (s-8).toNat ∨ s.toNat ≤ a.toNat) ∧
  (a.toNat < 0x222ae0 ∨ 0x629300 ≤ a.toNat)

theorem Effects.frame (h : Effects words i m s bp n) (hi : i < 256) (st : Stack s) :
    Frame (Fixed s) m n := by
  intro a ha
  have b := inodeAddr_bounds hi
  have p := st.prev
  unfold Fixed at ha
  unfold Stack at st
  apply (saved_frame st m bp |>.trans_append h.writes).outside
  simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
  omega

theorem Effects.stack (h : Effects words i m s bp n) (hi : i < 256) (st : Stack s) :
    memLoad n (s-8) 64 = bp ∧ memLoad n s 64 = memLoad m s 64 := by
  have p := st.prev
  unfold Stack at st
  rw [load_above_slot hi h.writes (by omega) (by omega),
    load_above_slot hi h.writes (by omega) (by omega)]
  exact ⟨memLoad_memStore_same64 _ _ _,
    KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)⟩

end Kernel.Proofs.Direct.FsRecovery.Inode
