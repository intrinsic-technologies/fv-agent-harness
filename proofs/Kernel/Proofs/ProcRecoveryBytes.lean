import Kernel.Proofs.LoaderSpanMemory
import X86Proofs.Program.ReadWrite.LE
import Kernel.Proofs.Chunks

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192

def FileBytes (m : Ram) (a : Addr) (b : ByteArray) (off n : Nat) : Prop :=
  X86Proofs.Bytes m a n (fun i => baByte b (off + i))

variable {m : Ram} {a : Addr} {b : ByteArray} {off n : Nat}

theorem FileBytes.source (h : LoaderSpan.Contents m a b) : FileBytes m a b 0 b.size := by
  intro i hi
  change peek m (a + BitVec.ofNat 64 i) = some (baByte b (0+i))
  rw [Nat.zero_add, baByte, dite_eq_left hi]
  exact h.byte i hi

theorem FileBytes.sub (h : FileBytes m a b off n) (d k : Nat) (fit : d + k ≤ n) :
    FileBytes m (a + BitVec.ofNat 64 d) b (off + d) k := by
  unfold FileBytes at *
  exact (h.sub d k fit).congr (fun i _ => by rw [Nat.add_assoc])

theorem FileBytes.copy {r : Ram} {p : Addr} (h : FileBytes m a b off n)
    (copied : ∀ i < n, peek r (p + BitVec.ofNat 64 i) = peek m (a + BitVec.ofNat 64 i)) :
    FileBytes r p b off n :=
  fun i hi => (copied i hi).trans (h i hi)

theorem FileBytes.read8 (h : FileBytes m a b off n) (d : Nat) (fit : d < n) :
    memLoad m (a + BitVec.ofNat 64 d) 8 = (baByte b (off+d)).toBitVec :=
  X86Proofs.Bytes.loadByte h d fit

private theorem read_le {k : Nat} (h : FileBytes m a b off k) :
    (memLoad m a (8*k)).toNat = leNat k (fun i => baByte b (off+i)) := by
  rw [memLoad_toNat]
  apply leNat_congr
  intro i hi
  change (peek m _).getD 0 = _
  rw [show peek m (a + BitVec.ofNat 64 i) = some (baByte b (off+i)) from h i hi]
  rfl

private theorem le16 (b : ByteArray) (p : Nat) :
    leNat 2 (fun i => baByte b (p+i)) = baU16LE b p := by
  change (baByte b p).toNat + 256 * ((baByte b (p+1)).toNat + 256 * 0) = _
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm]
  rfl

private theorem le32 (b : ByteArray) (p : Nat) :
    leNat 4 (fun i => baByte b (p+i)) = baU32LE b p := by
  rw [leNat_add 2 2, le16]
  simp only [← Nat.add_assoc]
  rw [le16, Nat.mul_comm]
  rfl

private theorem le64 (b : ByteArray) (p : Nat) :
    leNat 8 (fun i => baByte b (p+i)) = baU64LE b p := by
  rw [leNat_add 4 4, le32]
  simp only [← Nat.add_assoc]
  rw [le32, Nat.mul_comm]
  rfl

theorem FileBytes.read16 (h : FileBytes m a b off n) (d : Nat) (fit : d+2 ≤ n) :
    (memLoad m (a + BitVec.ofNat 64 d) 16).toNat = baU16LE b (off+d) :=
  (read_le (h.sub d 2 fit)).trans (le16 _ _)

theorem FileBytes.read32 (h : FileBytes m a b off n) (d : Nat) (fit : d+4 ≤ n) :
    (memLoad m (a + BitVec.ofNat 64 d) 32).toNat = baU32LE b (off+d) :=
  (read_le (h.sub d 4 fit)).trans (le32 _ _)

theorem FileBytes.read64 (h : FileBytes m a b off n) (d : Nat) (fit : d+8 ≤ n) :
    (memLoad m (a + BitVec.ofNat 64 d) 64).toNat = baU64LE b (off+d) :=
  (read_le (h.sub d 8 fit)).trans (le64 _ _)

end Kernel.Proofs.Direct.ProcRecovery
