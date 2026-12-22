import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.Certificate

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def PipeArea (a : Addr) := 0x211d60 ≤ a.toNat ∧ a.toNat < 0x222ae0

def BootPipe (m : Ram) (p : Nat) : Prop :=
  let b := pipeAddr lm p
  memLoad m b 32 = 1 ∧ memLoad m (b+4) 32 = 1 ∧ memLoad m (b+8) 32 = 1 ∧
  memLoad m (b+12) 32 = 0 ∧ memLoad m (b+16) 32 = 0

def BootFile (m : Ram) (j : Nat) : Prop :=
  let b := openFileAddr lm j
  memLoad m b 32 = 1 ∧ memLoad m (b+4) 32 = BitVec.ofNat 32 (3+j%2) ∧
  memLoad m (b+8) 32 = BitVec.ofNat 32 (j/2) ∧
  memLoad m (b+12) 32 = BitVec.ofNat 32 (j%2) ∧ memLoad m (b+16) 64 = 0

structure BootPipes (n : Nat) (m : Ram) : Prop where
  bound : n ≤ 4
  pipes : ∀ p, p < n → BootPipe m p
  files : ∀ j, j < 2*n → BootFile m j
  unused : ∀ p, n ≤ p → p < 16 → memLoad m (pipeAddr lm p) 32 = 0
  free : ∀ j, 2*n ≤ j → j < 128 → memLoad m (openFileAddr lm j) 32 = 0

variable {n p j : Nat} {m r : Ram}

theorem pipe_nat (small : p < 16) : (pipeAddr lm p).toNat = 0x212960 + 0x1018*p :=
  addr_nat (n := 0x212960 + 0x1018*p) (by omega)

theorem file_nat (small : j < 128) : (openFileAddr lm j).toNat = 0x211d60 + 24*j :=
  addr_nat (n := 0x211d60 + 24*j) (by omega)

theorem BootPipes.empty (files : ∀ j : Fin 128, memLoad m (openFileAddr lm j.val) 32 = 0)
    (pipes : ∀ p : Fin 16, memLoad m (pipeAddr lm p.val) 32 = 0) :
    BootPipes 0 m :=
  ⟨by decide,fun _ h => False.elim (by omega),fun _ h => False.elim (by omega),
   fun i _ hi => pipes ⟨i,hi⟩,fun i _ hi => files ⟨i,hi⟩⟩

theorem BootPipes.used (h : BootPipes n m) (small : p < 16) :
    memLoad m (pipeAddr lm p) 32 = if p < n then 1 else 0 := by
  split
  · exact (h.pipes p (by assumption)).1
  · exact h.unused p (by omega) small

private theorem frameRow {a : Addr} (area : Frame PipeArea m r)
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + 24 ≤ 0x222ae0)
    (off width : Nat) (bound : off + width/8 ≤ 24) :
    memLoad r (a + BitVec.ofNat 64 off) width =
    memLoad m (a + BitVec.ofNat 64 off) width := by
  apply area.load
  unfold Inside
  rw [addr_sum _ _ (by omega)]
  exact ⟨by omega,by omega,by intro x l u; unfold PipeArea; omega⟩

theorem BootPipes.frame (h : BootPipes n m) (area : Frame PipeArea m r) :
    BootPipes n r := by
  have bound := h.bound
  have pipe (q : Nat) (small : q < 16) :=
    frameRow (a := pipeAddr lm q) area (by rw [pipe_nat small]; omega)
      (by rw [pipe_nat small]; omega)
  have file (q : Nat) (small : q < 128) :=
    frameRow (a := openFileAddr lm q) area (by rw [file_nat small]; omega)
      (by rw [file_nat small]; omega)
  refine ⟨bound,?_,?_,?_,?_⟩
  · intro q small
    have eq := pipe q (by omega)
    have base := eq 0 32 (by decide)
    rw [BitVec.add_zero] at base
    unfold BootPipe
    dsimp only
    simp only [BitVec.ofNat_eq_ofNat]
    rw [base,eq 4 32 (by decide),eq 8 32 (by decide),eq 12 32 (by decide),eq 16 32 (by decide)]
    exact h.pipes q small
  · intro q small
    have eq := file q (by omega)
    have base := eq 0 32 (by decide)
    rw [BitVec.add_zero] at base
    unfold BootFile
    dsimp only
    simp only [BitVec.ofNat_eq_ofNat]
    rw [base,eq 4 32 (by decide),eq 8 32 (by decide),eq 12 32 (by decide),eq 16 64 (by decide)]
    exact h.files q small
  · intro q lo hi
    have base := pipe q hi 0 32 (by decide)
    rw [BitVec.add_zero] at base
    exact base.trans (h.unused q lo hi)
  · intro q lo hi
    have base := file q hi 0 32 (by decide)
    rw [BitVec.add_zero] at base
    exact base.trans (h.free q lo hi)

private theorem read32 {a : Addr} (low : a.toNat+4 ≤ 2^30) {v : UInt32}
    (value : memLoad m a 32 = v.toBitVec) : ramReadU32 m a = v := by
  let u : Uart.Bus := ⟨m,0,[],[]⟩
  exact UInt32.toBitVec_inj.mp ((BusMemory.load_dword u a low).symm.trans
    ((BusMemory.load_ram u a 32 low).trans value))

private theorem read64 {a v : Addr} (low : a.toNat+8 ≤ 2^30)
    (value : memLoad m a 64 = v) : ramReadU64 m a = v := by
  let u : Uart.Bus := ⟨m,0,[],[]⟩
  exact (BusMemory.load_word u a low).symm.trans ((BusMemory.load_ram u a 64 low).trans value)

private theorem row_bound {a : Addr} (small : a.toNat+24 ≤ 2^30)
    (off width : Nat) (bound : off+width ≤ 24) :
    (a+BitVec.ofNat 64 off).toNat + width ≤ 2^30 := by
  rw [addr_sum _ _ (by omega)]
  omega

theorem BootPipes.final (h : BootPipes 4 m) :
    (∀ p : Fin 4, let b := pipeAddr lm p.val
      ramReadU32 m b = 1 ∧ ramReadU32 m (b+4) = 1 ∧ ramReadU32 m (b+8) = 1 ∧
      ramReadU32 m (b+12) = 0 ∧ ramReadU32 m (b+16) = 0) ∧
    (∀ j : Fin 8, let b := openFileAddr lm j.val
      ramReadU32 m b = 1 ∧ ramReadU32 m (b+4) = (3+j.val%2).toUInt32 ∧
      ramReadU32 m (b+8) = (j.val/2).toUInt32 ∧
      ramReadU32 m (b+12) = (j.val%2).toUInt32 ∧ ramReadU64 m (b+16) = 0) := by
  constructor
  · intro q
    have := pipe_nat (p := q.val) (by omega)
    obtain ⟨a,b,c,d,e⟩ := h.pipes q.val q.isLt
    have low := row_bound (a := pipeAddr lm q.val) (by omega)
    exact ⟨read32 (by omega) a,read32 (low 4 4 (by decide)) b,
      read32 (low 8 4 (by decide)) c,read32 (low 12 4 (by decide)) d,
      read32 (low 16 4 (by decide)) e⟩
  · intro q
    have := file_nat (j := q.val) (by omega)
    obtain ⟨a,b,c,d,e⟩ := h.files q.val q.isLt
    have low := row_bound (a := openFileAddr lm q.val) (by omega)
    exact ⟨read32 (by omega) a,read32 (low 4 4 (by decide)) b,
      read32 (low 8 4 (by decide)) c,read32 (low 12 4 (by decide)) d,
      read64 (low 16 8 (by decide)) e⟩

end Kernel.Proofs.Direct.FsRun
