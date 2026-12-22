import Kernel.Proofs.FsRecoveryPutRelease

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192

variable {m n : Ram} {v o : BitVec 32} {words i p off : Nat} {s bp : Addr}

def pipeWrites (p : Nat) : List Prelude.MemoryRegion := [⟨0x212960 + 4120*p,20⟩]

theorem pipe_frame (m : Ram) (hp : p < 16) (ho : off = 4 ∨ off = 8) :
    RamWriteFrame m (pipeMemory m p off) (pipeWrites p) := by
  have a := pipeField_toNat (i := p) (off := off) (by omega)
  have b := pipeField_toNat (i := p) (off := 0) (by omega)
  have c := pipeField_toNat (i := p) (off := 12) (by omega)
  have h : RamWriteFrame m (reduce m p off) (pipeWrites p) :=
    (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by dsimp only; omega))
  simp only [pipeMemory]
  split
  · refine (h.memStore _ ?_).memStore _ ?_ <;> exact inRegions_head (by dsimp only; omega)
  · exact h

def inodeWrites (s : Addr) (i : Nat) : List Prelude.MemoryRegion :=
  [⟨(inodeRefs i).toNat,4⟩,⟨(s-8).toNat,8⟩,⟨(s-8-8).toNat,8⟩,
    ⟨(inodeAddr i).toNat,8296⟩,blkBitmapRegion]

theorem inode_frame (hi : i < 256) (st : Room s 16)
    (e : Direct.FsRecovery.Inode.Effects words i (inodeEntry m s i) (s-8) bp n) :
    RamWriteFrame m n (inodeWrites s i) := by
  have := inodeAddr_bounds hi
  have := refsOffset hi
  have d : RamWriteFrame m (decInode m i) [⟨(inodeRefs i).toNat,4⟩] :=
    store_frame _ _ _ (by omega)
  have push := Direct.FsRecovery.Inode.saved_frame (st.inode (by decide)) (decInode m i) 0x202274
  have nested := Direct.FsRecovery.Inode.saved_frame
    ((Room.next (n := 8) st).inode (by decide)) (inodeEntry m s i) bp
  exact ((d.trans_append push).trans_append nested).trans_append e.writes

def ReleaseFixed (s a : Addr) :=
  (a.toNat + 16 < s.toNat ∨ s.toNat ≤ a.toNat) ∧
  (a.toNat < 0x222ae0 ∨ 0x629300 ≤ a.toNat) ∧
  ∀ p : Fin 16, a.toNat < 0x212960 + 4120*p.val ∨ 0x212960 + 4120*p.val + 20 ≤ a.toNat

theorem Released.frame (h : Released m s bp v o words n) (st : Room s 16) :
    Frame (ReleaseFixed s) m n := by
  intro a ha
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    apply (pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)).outside
    have sep := ha.2.2 ⟨o.toNat,hp⟩
    simp only [pipeWrites,outside_cons,outside_nil]
    dsimp only at sep
    omega
  | inode _ hi _ e =>
    apply (inode_frame hi st e).outside
    have := (st.inode (by decide)).prev
    have := ((Room.next (n := 8) st).inode (by decide)).prev
    have := inodeAddr_bounds hi
    have := refsOffset hi
    obtain ⟨stack,away,_⟩ := ha
    unfold Room at st
    simp only [inodeWrites,outside_cons,outside_nil,blkBitmapRegion]
    omega

theorem Released.stack (h : Released m s bp v o words n) (st : Room s 16)
    {a : Addr} (lo : s.toNat ≤ a.toNat) (hi : a.toNat+8 ≤ 0x1240000) :
    memLoad n a 64 = memLoad m a 64 := by
  apply (h.frame st).load
  unfold Room at st
  refine ⟨by omega,by omega,fun b l _ => ?_⟩
  exact ⟨.inr (by omega),.inr (by omega),fun p => .inr (by omega)⟩

theorem tables_high {ws : List Prelude.MemoryRegion} (f : RamWriteFrame m n ws)
    (high : ∀ w ∈ ws, 0x222ae0 ≤ w.start) : PreservesTables m n := by
  apply PreservesTables.of_frame f
  apply readsOutside_tables
  intro w hw
  have := high _ hw
  apply fdInvSupport_cases <;> simp only [procsRegion,ofilesRegion,pipesRegion] <;> omega

theorem pipe_tables (m : Ram) (hp : p < 16) (ho : off = 4 ∨ off = 8) :
    PreservesTables m (pipeMemory m p off) := by
  have d : PreservesTables m (reduce m p off) :=
    OfilePut.pipe_count_store m ⟨p,hp⟩ off ho _
  simp only [pipeMemory]
  split
  · exact PreservesTables.trans (PreservesTables.trans d (OfilePut.pipe_free_store _ ⟨p,hp⟩))
      (OfilePut.pipe_reset_store _ ⟨p,hp⟩)
  · exact d

theorem Released.tables (h : Released m s bp v o words n) (st : Room s 16) :
    PreservesTables m n := by
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    exact pipe_tables m hp (by rcases which with h | h <;> omega)
  | inode _ hi _ e =>
    apply tables_high (inode_frame hi st e)
    have := (st.inode (by decide)).prev
    have := ((Room.next (n := 8) st).inode (by decide)).prev
    have := inodeAddr_bounds hi
    have := refsOffset hi
    unfold Room at st
    simp only [inodeWrites,List.mem_cons,List.mem_nil_iff,or_false]
    rintro w (rfl|rfl|rfl|rfl|rfl) <;> simp only [blkBitmapRegion] <;> omega

theorem Released.inv (h : Released m s bp v o words n) (inv : RamfsInv words m) :
    RamfsInv words n := by
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    apply inv.frame_off (pipe_frame m hp (by rcases which with h | h <;> omega))
    simp [pipeWrites]
    omega
  | inode _ _ _ e => exact e.inv

theorem pipe_free (hp : p < 16) :
    ∀ r ∈ secretMetaRegions, RegionFree (pipeWrites p) r := by
  intro r hr
  have cases : r = inodesRegion ∨ r = blkBitmapRegion ∨ r = ofilesRegion := by
    simpa [secretMetaRegions] using hr
  rcases cases with rfl | rfl | rfl <;>
    simp [RegionFree,RegionApart,pipeWrites,inodesRegion,blkBitmapRegion,ofilesRegion] <;> omega

theorem Released.secret {nk : Nat} {ksz : Addr}
    (h : Released m s bp v o words n) (st : Room s 16) (sec : SecretInv nk ksz m) :
    SecretInv nk ksz n := by
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    exact sec.frame (pipe_frame m hp (by rcases which with h | h <;> omega)) (pipe_free hp)
  | inode _ hi _ e => exact e.secret nk ksz (inodeEntry_secret hi st sec)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
