import Kernel.Proofs.ProcRecoveryStaged
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def scratch := Window 0x629580 0x3c0

variable {m t : Ram} {info src size : Addr} {count : Nat}

theorem header_frame (fr : Frame scratch m t) (h : EhdrMagicValid m) : EhdrMagicValid t := by
  have inside : Inside scratch elfEhdrAddr 64 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    unfold scratch Window
    change 0x629580 ≤ p.toNat at lo
    change p.toNat < 0x629580 + 64 at hi
    omega
  have b : Inside scratch elfEhdrAddr 1 :=
    ⟨by decide,inside.2.1,fun p lo hi => inside.2.2 p lo (by omega)⟩
  obtain ⟨a,c,d,e,f,g,j,k,l,lo,hi⟩ := h
  refine ⟨(fr.load (n := 8) b).trans a,
    (fr.load (n := 8) (inside.sub 1 1 (by decide))).trans c,
    (fr.load (n := 8) (inside.sub 2 1 (by decide))).trans d,
    (fr.load (n := 8) (inside.sub 3 1 (by decide))).trans e,
    (fr.load (n := 8) (inside.sub 4 1 (by decide))).trans f,
    (fr.load (n := 8) (inside.sub 5 1 (by decide))).trans g,
    (fr.load (n := 16) (inside.sub 16 2 (by decide))).trans j,
    (fr.load (n := 16) (inside.sub 18 2 (by decide))).trans k,
    (fr.load (n := 16) (inside.sub 54 2 (by decide))).trans l,?_⟩
  have eq : memLoad t (elfEhdrAddr + 56) 16 = memLoad m (elfEhdrAddr + 56) 16 :=
    fr.load (inside.sub 56 2 (by decide))
  rw [eq]
  exact ⟨lo,hi⟩

theorem row_frame (fr : Frame scratch m t) (i : Nat) (hi : i < 16) :
    phType t (phAt i) = phType m (phAt i) ∧
    phOff t (phAt i) = phOff m (phAt i) ∧ phVa t (phAt i) = phVa m (phAt i) ∧
    phFilesz t (phAt i) = phFilesz m (phAt i) ∧ phMemsz t (phAt i) = phMemsz m (phAt i) := by
  have pos : (phAt i).toNat = 0x6295c0 + 56*i := phdr0_toNat_eq hi
  have area : Inside scratch (phAt i) 56 :=
    ⟨by omega,by omega,fun p lo up => ⟨by omega,by omega⟩⟩
  have ty : Inside scratch (phAt i) 4 :=
    ⟨by omega,by omega,fun p lo up => ⟨by omega,by omega⟩⟩
  exact ⟨fr.load (n := 32) ty,fr.load (n := 64) (area.sub 8 8 (by decide)),
    fr.load (n := 64) (area.sub 16 8 (by decide)),fr.load (n := 64) (area.sub 32 8 (by decide)),
    fr.load (n := 64) (area.sub 40 8 (by decide))⟩

theorem table_frame (fr : Frame scratch m t) (h : ValidatedPhdrs m count size) :
    ValidatedPhdrs t count size := by
  obtain ⟨lo,hi,all⟩ := h
  refine ⟨lo,hi,?_⟩
  intro i he
  obtain ⟨ty,off,va,fs,ms⟩ := row_frame fr i (by omega)
  change phType t (phAt i) ≠ 2 ∧ phType t (phAt i) ≠ 3 ∧
    (phType t (phAt i) = 1 → PhdrValid t (phAt i) size)
  rw [ty]
  have r := all i he
  refine ⟨r.1,r.2.1,fun load => ?_⟩
  unfold PhdrValid
  dsimp only
  rw [off,va,fs,ms]
  exact r.2.2 load

theorem validated_frame (h : ValidatedElf m size info)
    (fr : Frame scratch m t) (dst : Frame (Window info.toNat 20) m t)
    (low : 0x100000 ≤ info.toNat) (high : info.toNat + 20 ≤ 2^30) :
    ValidatedElf t size info := by
  have area : Inside (Window info.toNat 20) info 20 :=
    ⟨high,low,fun _ l u => ⟨l,u⟩⟩
  have entry : memLoad t info 64 = memLoad m info 64 :=
    dst.load ⟨by omega,low,fun _ l u => ⟨l,by omega⟩⟩
  have brk : memLoad t (info+8) 64 = memLoad m (info+8) 64 :=
    dst.load (area.sub 8 8 (by decide))
  obtain ⟨hdr,n,tbl,count,rest⟩ := h
  refine ⟨header_frame fr hdr,n,table_frame fr tbl,
    (dst.load (n := 32) (area.sub 16 4 (by decide))).trans count,?_⟩
  rw [entry,brk]
  exact rest

theorem size_frame (fr : Frame (Window src.toNat 24) m t)
    (low : 0x100000 ≤ src.toNat) (high : src.toNat + 24 ≤ 2^30) :
    elfSrcSize t src = elfSrcSize m src := by
  have area : Inside (Window src.toNat 24) src 24 :=
    ⟨high,low,fun _ l u => ⟨l,u⟩⟩
  exact fr.load (n := 64) (area.sub 16 8 (by decide))

end Kernel.Proofs.Direct.ProcRecovery
