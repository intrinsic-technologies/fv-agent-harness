import Harness.Proofs.SpecSupport.Network.TCP.Fold

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

def total : Bytes → Nat
  | [] => 0
  | [a] => (two a 0).toNat
  | a :: b :: xs => (two a b).toNat + total xs

theorem total_bound (bs : Bytes) : total bs ≤ bs.length * 65535 := by
  match bs with
  | [] => exact Nat.zero_le _
  | [a] =>
    have := (two a 0).toNat_lt
    rw [total]
    simp only [List.length_cons,List.length_nil]
    omega
  | a :: b :: bs =>
    have := (two a b).toNat_lt
    have ih := total_bound bs
    rw [total,List.length_cons,List.length_cons]
    omega

theorem total_append (xs ys : Bytes) (even : xs.length % 2 = 0) :
    total (xs ++ ys) = total xs + total ys := by
  match xs with
  | [] => simp [total]
  | [_] => contradiction
  | a :: b :: xs =>
    have small : xs.length % 2 = 0 := by simp only [List.length_cons] at even; omega
    rw [List.cons_append,List.cons_append,total,total_append xs ys small,total,Nat.add_assoc]

theorem total_be16 (x : Nat) :
    total (be16 x) = x % 65536 := by
  simp [be16,total,two_nat]
  omega

private theorem peel (f : ByteArray) (pos n : Nat) (acc : UInt32) :
    csumAddBytes acc f pos (n+2) =
    csumAddBytes (acc + (loadBe16 f pos).toUInt32) f (pos+2) n := by
  unfold csumAddBytes
  simp only [show (n+2)/2 = n/2 + 1 by omega,show (n+2)%2 = n%2 by omega,
    csumAddPairs,show pos+2*(n/2+1) = pos+2+2*(n/2) by omega]

theorem accumulate (pre bs post : Bytes) (acc : UInt32) :
    csumAddBytes acc (buffer (pre ++ bs ++ post)) pre.length bs.length =
      acc + (total bs).toUInt32 := by
  match bs with
  | [] => simp [csumAddBytes,csumAddPairs,total]
  | [a] =>
    simp only [csumAddBytes,List.length_singleton,show 1/2 = 0 by decide,
      csumAddPairs,show 1%2 = 1 by decide,beq_self_eq_true,↓reduceIte,
      Nat.mul_zero,Nat.add_zero,List.append_assoc,List.singleton_append,first,total]
    congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32,two_nat]
    simp [Nat.shiftLeft_eq]
  | a :: b :: xs =>
    have eq : pre ++ a :: b :: xs ++ post = (pre ++ [a,b]) ++ xs ++ post := by
      simp [List.append_assoc]
    have w : loadBe16 (buffer (pre ++ a :: b :: xs ++ post)) pre.length = two a b := by
      rw [List.append_assoc,List.cons_append,List.cons_append,read_two]
    rw [List.length_cons,List.length_cons,peel,w,eq,
      show pre.length + 2 = (pre ++ [a,b]).length by simp,
      accumulate (pre ++ [a,b]) xs post _,total]
    simp [Nat.toUInt32,UInt32.ofNat_add,UInt32.add_assoc]

end JobChannel.Network.TCP
