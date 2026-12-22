import Kernel.Proofs.ChildVectorSegments
import X86Proofs.Program.ReadWrite.LE

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def pairAt (m : Ram) (q : Addr) : Iovec :=
  (memLoad m q 64, memLoad m (q+8) 64)

def unpack (m : Ram) (q : Addr) (n : Nat) : List Iovec :=
  (List.range n).map fun k => pairAt m (q + bump (16*k))

def Packed (m : Ram) (q : Addr) (xs : List Iovec) : Prop :=
  ∀ k (h : k < xs.length), pairAt m (q + bump (16*k)) = xs[k]

def Consecutive (m : Ram) (q : Addr) (xs : List UInt8) : Prop :=
  ∀ k (h : k < xs.length), xs[k] = memByte m (q + bump k)

variable {m : Ram} {q : Addr} {n : Nat} {xs ys : List UInt8}

theorem unpack_length : (unpack m q n).length = n := by
  simp only [unpack,List.length_map,List.length_range]

theorem unpack_packed : Packed m q (unpack m q n) := by
  intro k hk
  simp only [unpack,List.getElem_map,List.getElem_range]

theorem Consecutive.append (left : Consecutive m q xs)
    (right : Consecutive m (q + bump xs.length) ys) : Consecutive m q (xs ++ ys) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases lt : k < xs.length
  · rw [List.getElem_append_left lt]
    exact left k lt
  have le := Nat.le_of_not_lt lt
  rw [List.getElem_append_right le,right (k-xs.length) (by omega)]
  unfold bump
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le le]

theorem wordBytes (m : Ram) (q : Addr) :
    Consecutive m q (Elf.littleEndianBytes (memLoad m q 64).toNat 8).data.toList := by
  unfold Elf.littleEndianBytes
  rw [List.toList_toArray]
  intro k hk
  rw [List.length_map,List.length_range] at hk
  rw [List.getElem_map,List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [Nat.toUInt8,UInt8.toNat_ofNat',Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact (congrArg (fun a => a / 256^k % 256) (memLoad_toNat m q 8)).trans
    (leNat_byte 8 _ hk)

theorem pairBytes (m : Ram) (q : Addr) : Consecutive m q (encode (pairAt m q)) := by
  refine (wordBytes m q).append ?_
  have len : (Elf.littleEndianBytes (memLoad m q 64).toNat 8).data.toList.length = 8 := by
    simp [Elf.littleEndianBytes]
  rw [len]
  exact wordBytes m (q+8)

theorem encoded_length (entries : List Iovec) :
    (entries.flatMap encode).length = 16 * entries.length := by
  induction entries with
  | nil => rfl
  | cons a rest ih =>
    have len : (encode a).length = 16 := by simp [encode,Elf.littleEndianBytes]
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons]
    omega

theorem unpack_bytes (m : Ram) (q : Addr) (n : Nat) :
    Consecutive m q ((unpack m q n).flatMap encode) := by
  induction n with
  | zero =>
    intro k hk
    rw [encoded_length,unpack_length] at hk
    omega
  | succ n ih =>
    have step : unpack m q (n+1) = unpack m q n ++ [pairAt m (q + bump (16*n))] := by
      simp only [unpack,List.range_succ,List.map_append,List.map_singleton]
    rw [step,List.flatMap_append,List.flatMap_singleton]
    apply ih.append
    rw [encoded_length,unpack_length]
    exact pairBytes m _

end Kernel.Proofs.Direct.ChildVector
