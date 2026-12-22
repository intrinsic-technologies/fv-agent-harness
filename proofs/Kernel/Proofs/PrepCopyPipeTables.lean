import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.FsRunFrame
import Kernel.Proofs.PrepCopyPipeTrace

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {p : Fin 16} {m r : Ram} {x y : View} {n : Nat}

theorem header_read (m : Ram) (p : Fin 16) :
    pipeHeader m p = ⟨(memLoad m (base p) 32).toNat, (memLoad m (base p+4) 32).toNat,
      (memLoad m (base p+8) 32).toNat,(head m p).toNat,(count m p).toNat⟩ := by
  rw [Linked.pipeHeader_eq]
  simp only [FsRun.linked_pipe,BitVec.add_zero]
  rfl

theorem beforeRows {a : Addr} (lo : 0x20d210 ≤ a.toNat) (hi : a.toNat + 4 ≤ 0x212960) :
    Inside (fixedByte p) a 4 := by
  refine ⟨by omega,by omega,?_⟩
  intro q l u
  unfold fixedByte tableByte Window
  rw [head_nat]
  omega

theorem slotInside (i : Fin 16) (d : Fin 32) :
    Inside (fixedByte p) (fdAddr lm i d) 4 := by
  apply beforeRows <;> rw [FsRecovery.descriptor_nat] <;> omega

theorem fileInside (j : Fin 128) (off : Nat) (hi : off ≤ 8) :
    Inside (fixedByte p) (openFileAddr lm j.val + bump off) 4 := by
  have a := FsRun.file_nat j.isLt
  have b : (openFileAddr lm j.val + bump off).toNat =
      (openFileAddr lm j.val).toNat + off := addr_sum _ _ (by omega)
  apply beforeRows <;> omega

theorem pipeInside (i : Fin 16) (off : Nat) (hi : off ≤ 16) (safe : i ≠ p ∨ off ≤ 8) :
    Inside (fixedByte p) (base i + bump off) 4 := by
  have a : (base i).toNat = 0x212960 + 0x1018*i.val := FsRun.pipe_nat i.isLt
  have b : (base i + bump off).toNat = (base i).toNat + off := addr_sum _ _ (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro q l u
  unfold fixedByte tableByte Window
  rw [head_nat]
  omega

theorem usedInside (p i : Fin 16) : Inside (fixedByte p) (base i) 4 := by
  have h := pipeInside (p := p) i 0 (by decide) (.inr (by decide))
  simpa only [bump,BitVec.add_zero] using h

theorem refsInside (p : Fin 16) (j : Fin 128) :
    Inside (fixedByte p) (openFileAddr lm j.val) 4 := by
  have h := fileInside (p := p) j 0 (by decide)
  simpa only [bump,BitVec.add_zero] using h

theorem FixedRows.word (h : FixedRows p m r) {a : Addr} (ha : Inside (fixedByte p) a 4) :
    ramReadU32 m a = ramReadU32 r a := by
  have eq : BitVec.ofNat 64 a.toNat = a := by simp
  suffices ramReadU32 m (BitVec.ofNat 64 a.toNat) =
      ramReadU32 r (BitVec.ofNat 64 a.toNat) by rw [eq] at this; exact this
  apply Registry.read32_eq
  intro j hj
  rw [BitVec.ofNat_add,eq]
  exact (h _ (ha.byte j hj)).symm

theorem FixedRows.same (h : FixedRows p m r) : FsRun.SameChannels m r :=
  ⟨fun i d => h.word (slotInside i d),
   fun j => h.word (refsInside p j),
   fun j => h.word (fileInside j 4 (by decide)),
   fun j => h.word (fileInside j 8 (by decide)),
   fun i => h.word (usedInside p ⟨i.val,by omega⟩)⟩

theorem FixedRows.slot (h : FixedRows p m r) (i : Fin 16) (d : Fin 32) :
    ramReadU16 m (fdAddr lm i d) = ramReadU16 r (fdAddr lm i d) := by
  rw [FsRun.fd_low,FsRun.fd_low,h.same.fd]

theorem FixedRows.balanced (h : FixedRows p m r) (bal : FsRun.Balanced m) :
    FsRun.Balanced r := bal.frame h.slot h.same.refs

theorem FixedRows.file (h : FixedRows p m r) (j : Fin 128) : openFile r j = openFile m j := by
  rw [FsRun.file_read,FsRun.file_read]
  erw [Frame.load h (n := 32) (refsInside p j),
      Frame.load h (n := 32) (fileInside j 4 (by decide)),
      Frame.load h (n := 32) (fileInside j 8 (by decide))]
  rfl

theorem FixedRows.header (h : FixedRows p m r) (i : Fin 16) :
    (pipeHeader r i).used = (pipeHeader m i).used ∧
    (pipeHeader r i).readers = (pipeHeader m i).readers ∧
    (pipeHeader r i).writers = (pipeHeader m i).writers := by
  rw [header_read,header_read]
  dsimp only
  erw [Frame.load h (n := 32) (usedInside p i),
      Frame.load h (n := 32) (pipeInside i 4 (by decide) (.inr (by decide))),
      Frame.load h (n := 32) (pipeInside i 8 (by decide) (.inr (by decide)))]
  exact ⟨rfl,rfl,rfl⟩

theorem FixedRows.ends (h : FixedRows p m r) (a : FsRun.Ends m) : FsRun.Ends r := by
  refine a.keep ?_ h.header
  intro j
  rw [h.file]
  exact ⟨Iff.rfl,rfl,rfl⟩

theorem FixedRows.other (h : FixedRows p m r) (i : Fin 16) (ne : i ≠ p) :
    head r i = head m i ∧ count r i = count m i :=
  ⟨Frame.load h (n := 32) (pipeInside i 12 (by decide) (.inl ne)),
   Frame.load h (n := 32) (pipeInside i 16 (by decide) (.inl ne))⟩

theorem FixedRows.tables (h : FixedRows p m r) (t : FdTables m)
    (present : ∀ q, (peek m q).isSome → (peek r q).isSome)
    (row : (pipeHeader m p).used ≠ 0 → (head r p).toNat < 4096 ∧ (count r p).toNat ≤ 4096) :
    FdTables r := by
  refine ⟨fun region hr j hj => present _ (t.present region hr j hj),?_,?_,?_,?_⟩
  · intro i d
    rw [FsRun.slot_read,← h.slot,← FsRun.slot_read]
    exact t.slots i d
  · intro j
    rw [h.file]
    exact t.objects j
  · intro i used
    obtain ⟨u,a,b⟩ := h.header i
    rw [u] at used
    obtain ⟨headBound,countBound,readers,writers⟩ := t.pipes i used
    refine ⟨?_,?_,a.symm ▸ readers,b.symm ▸ writers⟩
    · rw [header_read] at headBound ⊢
      change (head r i).toNat < 4096
      by_cases eq : i = p
      · subst i; exact (row used).1
      · rw [(h.other i eq).1]; exact headBound
    · rw [header_read] at countBound ⊢
      change (count r i).toNat ≤ 4096
      by_cases eq : i = p
      · subst i; exact (row used).2
      · rw [(h.other i eq).2]; exact countBound
  · intro j excl i
    rw [h.file]
    exact t.fileExclusion j excl i

end Kernel.Proofs.Direct.PrepCopy.Pipe
