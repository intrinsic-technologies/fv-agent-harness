import Kernel.Proofs.ProcessFilesListFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Elf
open SlotModel.FsRun.FamilyFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def encoded {k : Nat} (v : BitVec k) := (littleEndianBytes v.toNat (k/8)).data.toList

def addr (i : Nat) := (0x629980 : Addr) + bump i

structure Padded (r : Ram) (j : Nat) (bytes : List UInt8) : Prop where
  data : Staged r bytes
  zeros : ∀ i, bytes.length ≤ i → i < 72*(j+1) → peek r (addr i) = some 0

variable {r s : Ram} {j k t : Nat} {bytes : List UInt8} {a : Addr}

theorem addrNat (i : Nat) (hi : i < 4096) : (addr i).toNat = 0x629980 + i := by
  unfold addr bump
  exact addr_sum 0x629980 i (by change 0x629980 + i < 2^64; omega)

theorem encodedLength (v : BitVec k) : (encoded v).length = k/8 := by
  simp [encoded,littleEndianBytes]

theorem encodedByte (v : BitVec k) (i : Nat) (h : i < (encoded v).length) :
    (encoded v)[i] = storedByte v i := by
  simp [encoded,littleEndianBytes,storedByte,Nat.toUInt8]

theorem encoded8 (v : UInt8) : encoded v.toBitVec = [v] := by
  change [v.toBitVec.toNat.toUInt8] = [v]
  simp [Nat.toUInt8]

theorem encoded16 : encoded (72#16) = [72,0] := by decide

theorem Staged.before (data : Staged r bytes) (length : bytes.length ≤ 4096)
    (fr : Frame (Window 0x629980 4096) r s) : Staged s bytes := by
  intro i hi
  refine Eq.trans ?_ (data i hi)
  apply fr
  change Window _ _ (addr i)
  unfold Window
  rw [addrNat i (by omega)]
  omega

theorem afterStore (v : BitVec k) (pos : a.toNat = 0x629980 + bytes.length)
    (hi : bytes.length + k/8 ≤ 4096) (ht : t < 4096)
    (miss : t < bytes.length ∨ bytes.length + k/8 ≤ t) :
    peek (memStore r a v) (addr t) = peek r (addr t) := by
  apply memStore_getElem?_of_ne
  intro i lt eq
  have h := congrArg BitVec.toNat eq
  rw [addrNat t ht,addr_sum _ _ (by omega)] at h
  omega

theorem Padded.store (h : Padded r j bytes) (v : BitVec k) (room : j < 56)
    (pos : a.toNat = 0x629980 + bytes.length) (endPos : bytes.length + k/8 ≤ 72*(j+1)) :
    Padded (memStore r a v) j (bytes ++ encoded v) := by
  constructor
  · intro i hi
    rw [List.length_append,encodedLength] at hi
    by_cases lt : i < bytes.length
    · rw [List.getElem_append_left lt]
      exact (afterStore v pos (by omega) (by omega : i < 4096) (.inl lt)).trans (h.data i lt)
    rw [List.getElem_append_right (by omega : bytes.length ≤ i),encodedByte]
    have eq : (0x629980 : Addr) + bump i = a + BitVec.ofNat 64 (i-bytes.length) := by
      apply BitVec.eq_of_toNat_eq
      change (addr i).toNat = _
      rw [addrNat i (by omega),addr_sum _ _ (by omega)]
      omega
    rw [eq]
    exact memStore_getElem?_self_of_le _ _ _ (by omega) _ (by omega)
  · intro i lo hi
    rw [List.length_append,encodedLength] at lo
    exact (afterStore v pos (by omega) (by omega : i < 4096) (.inr lo)).trans
      (h.zeros i (by omega) hi)

theorem Padded.finish (h : Padded r j bytes) (n : Nat)
    (endPos : bytes.length + n = 72*(j+1)) : Staged r (bytes ++ List.replicate n 0) := by
  intro i hi
  rw [List.length_append,List.length_replicate] at hi
  by_cases lt : i < bytes.length
  · rw [List.getElem_append_left lt]; exact h.data i lt
  rw [List.getElem_append_right (by omega : bytes.length ≤ i),List.getElem_replicate]
  exact h.zeros i (by omega) (by omega)

theorem pad {x y z : View} (data : Staged x.ram bytes) (length : bytes.length = 72*j)
    (room : j < 56) (zero : Direct.Fill.value x = 0)
    (post : Direct.Fill.Post 0x123feb0 0x204518 (dentsAddr j) 72 x y)
    (mt : Matches y z) : Padded z.ram j bytes := by
  have dst := dentsAddrNat room
  constructor
  · refine Staged.frame (n := z.ram) (m := y.ram) ?_ (by omega) mt.mem
    intro i hi
    refine Eq.trans ?_ (data i hi)
    apply post.frame
    change Direct.Fill.outside _ _ _ (addr i)
    unfold Direct.Fill.outside Direct.Fill.away Window
    rw [addrNat i (by omega),dst]
    simp only [BitVec.reduceToNat]
    omega
  · intro i lo hi
    refine (mt.mem _ (stagedInput i (by omega))).trans ?_
    have eq : addr i = BitVec.ofNat 64 ((dentsAddr j).toNat + (i-72*j)) := by
      apply BitVec.eq_of_toNat_eq
      rw [addrNat i (by omega),addr_nat (by omega)]
      omega
    change peek y.ram (addr i) = some 0
    rw [eq,post.filled _ (by omega),zero]

end Kernel.Proofs.Direct.ProcessFiles.Listing
