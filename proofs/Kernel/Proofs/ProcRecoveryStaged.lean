import Kernel.Proofs.ProcRecoveryBytes
import Kernel.Proofs.ProcRecoveryElf

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Spec.Elf Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {m : Ram} {b : ByteArray} {p : Addr}

def HeaderBytes (m : Ram) (b : ByteArray) := FileBytes m elfEhdrAddr b 0 64

def TableBytes (m : Ram) (b : ByteArray) :=
  FileBytes m elfPhdrsAddr b (baU64LE b 32) (56 * elfPhCount b)

theorem source_ranges (h : LoaderSpan.Contents m p b) (hv : ValidUserElf b) :
    FileBytes m p b 0 64 ∧
    FileBytes m (p + BitVec.ofNat 64 (baU64LE b 32)) b (baU64LE b 32) (56 * elfPhCount b) := by
  obtain ⟨lo,_,_,_,_,_,_,_,_,_,_,_,_,table,_⟩ := hv
  have span : baU64LE b 32 + elfPhCount b * 56 ≤ b.size := table
  have full := FileBytes.source h
  refine ⟨fun i hi => full i (by omega), ?_⟩
  simpa only [Nat.zero_add] using full.sub (baU64LE b 32) (56 * elfPhCount b) (by omega)

theorem HeaderBytes.magic (h : HeaderBytes m b) (hv : ValidUserElf b) :
    EhdrMagicValid m := by
  obtain ⟨_,_,b0,b1,b2,b3,b4,b5,et,em,es,lo,hi,_⟩ := hv
  unfold HeaderBytes at h
  have count : (memLoad m (elfEhdrAddr + 56) 16).toNat = elfPhCount b := h.read16 56 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h.read8 0 (by decide)).trans (congrArg UInt8.toBitVec b0)
  · exact (h.read8 1 (by decide)).trans (congrArg UInt8.toBitVec b1)
  · exact (h.read8 2 (by decide)).trans (congrArg UInt8.toBitVec b2)
  · exact (h.read8 3 (by decide)).trans (congrArg UInt8.toBitVec b3)
  · exact (h.read8 4 (by decide)).trans (congrArg UInt8.toBitVec b4)
  · exact (h.read8 5 (by decide)).trans (congrArg UInt8.toBitVec b5)
  · exact BitVec.eq_of_toNat_eq ((h.read16 16 (by decide)).trans et)
  · exact BitVec.eq_of_toNat_eq ((h.read16 18 (by decide)).trans em)
  · exact BitVec.eq_of_toNat_eq ((h.read16 54 (by decide)).trans es)
  · rw [count]; exact lo
  · rw [count]; exact hi

theorem HeaderBytes.entry (h : HeaderBytes m b) :
    (memLoad m 0x629598 64).toNat = elfEntry b :=
  FileBytes.read64 h 24 (by decide)

theorem HeaderBytes.offset (h : HeaderBytes m b) :
    (memLoad m 0x6295a0 64).toNat = baU64LE b 32 :=
  FileBytes.read64 h 32 (by decide)

theorem HeaderBytes.count (h : HeaderBytes m b) :
    (memLoad m 0x6295b8 16).toNat = elfPhCount b :=
  FileBytes.read16 h 56 (by decide)

def phAt (i : Nat) := elfPhdrsAddr + BitVec.ofNat 64 (56*i)

theorem TableBytes.atIndex (h : TableBytes m b) {i : Nat} (hi : i < elfPhCount b) :
    FileBytes m (phAt i) b (elfPhOff b i) 56 := by
  unfold phAt elfPhOff
  rw [Nat.mul_comm i 56]
  exact FileBytes.sub h (56*i) 56 (by omega)

theorem TableBytes.fields (h : TableBytes m b) {i : Nat} (hi : i < elfPhCount b) :
    let ph := parsePhdr b i
    (phType m (phAt i)).toNat = ph.pType ∧
    (phOff m (phAt i)).toNat = ph.pOffset ∧
    (phVa m (phAt i)).toNat = ph.pVaddr ∧
    (phFilesz m (phAt i)).toNat = ph.pFilesz ∧
    (phMemsz m (phAt i)).toNat = ph.pMemsz := by
  have row := h.atIndex hi
  have kind := row.read32 0 (by decide)
  rw [show phAt i + BitVec.ofNat 64 0 = phAt i from BitVec.add_zero _] at kind
  exact ⟨kind, row.read64 8 (by decide), row.read64 16 (by decide),
    row.read64 32 (by decide), row.read64 40 (by decide)⟩

theorem TableBytes.valid (h : TableBytes m b) (hv : ValidUserElf b) :
    ValidatedPhdrs m (elfPhCount b) (BitVec.ofNat 64 b.size) := by
  obtain ⟨_,bound,_,_,_,_,_,_,_,_,_,lo,hi,_,all,_⟩ := hv
  refine ⟨lo,hi,?_⟩
  intro i he
  obtain ⟨kind,off,va,fs,ms⟩ := h.fields he
  obtain ⟨nd,ni,load⟩ := all i he
  change phType m (phAt i) ≠ 2 ∧ phType m (phAt i) ≠ 3 ∧
    (phType m (phAt i) = 1 → PhdrValid m (phAt i) (BitVec.ofNat 64 b.size))
  refine ⟨fun eq => nd (kind.symm.trans (congrArg BitVec.toNat eq)),
    fun eq => ni (kind.symm.trans (congrArg BitVec.toNat eq)), ?_⟩
  intro eq
  obtain ⟨nz,sz,segment,low,high,stop⟩ := load (kind.symm.trans (congrArg BitVec.toNat eq))
  unfold PhdrValid
  dsimp only
  rw [off,va,fs,ms,addr_nat (by omega)]
  change _ ∧ _ ∧ _ ∧ _ ∧ USER_VA_BASE ≤ _ ∧ _ < USER_MMAP_BASE ∧ _ ≤ USER_MMAP_BASE - _
  exact ⟨sz,nz,by omega,by omega,low,high,by omega⟩

theorem entry_segment (head : HeaderBytes m b) (table : TableBytes m b)
    (hv : ValidUserElf b) :
    ∃ i < elfPhCount b, phType m (phAt i) = 1 ∧
      HeaderAccepted m (phAt i) (BitVec.ofNat 64 b.size) ∧
      (phVa m (phAt i)).toNat ≤ (memLoad m 0x629598 64).toNat ∧
      (memLoad m 0x629598 64).toNat < (phMemsz m (phAt i) + phVa m (phAt i)).toNat := by
  have valid := table.valid hv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,i,hi,kind,lo,top⟩ := hv
  obtain ⟨ty,_,va,_,ms⟩ := table.fields hi
  have load : phType m (phAt i) = 1 := BitVec.eq_of_toNat_eq (ty.trans kind)
  have ok : HeaderAccepted m (phAt i) (BitVec.ofNat 64 b.size) :=
    (headerAccepted_iff _ _ _).mpr ((valid.2.2 i hi).2.2 load)
  refine ⟨i,hi,load,ok,?_⟩
  rw [head.entry, ok.segment_end.1, va, ms]
  exact ⟨lo,top⟩

end Kernel.Proofs.Direct.ProcRecovery
