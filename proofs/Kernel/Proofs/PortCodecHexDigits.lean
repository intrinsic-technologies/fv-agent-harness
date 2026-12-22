import Kernel.Spec.PacketFilter

namespace Kernel.Proofs.Direct.Console.Hex
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def hexDigits (x n : Nat) : String :=
  String.ofList (((List.range n).reverse).map fun i =>
    let digit := x >>> (4 * i) &&& 15
    Char.ofNat (if digit < 10 then digit + 48 else digit + 87))

def hexMac (m : MacAddr) : String :=
  String.join (m.toBytes.data.toList.map fun b => hexDigits b.toNat 2)

def nibble (x i : Nat) := x >>> (4*i) &&& 15
def ascii (d : Nat) : UInt8 := (if d < 10 then d + 48 else d + 87).toUInt8

theorem nibble_lt (x i : Nat) : nibble x i < 16 := by
  change x >>> (4*i) &&& (2^4 - 1) < 2^4
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem char_bytes {d : Nat} (small : d < 16) :
    (String.ofList [Char.ofNat (if d < 10 then d+48 else d+87)]).toUTF8.data.toList =
      [ascii d] := by
  have all : ∀ i : Fin 16,
      (String.ofList [Char.ofNat (if i.val < 10 then i.val+48 else i.val+87)]).toUTF8.data.toList =
        [ascii i.val] := by decide +kernel
  exact all ⟨d,small⟩

private theorem append_bytes (a b : String) :
    (a ++ b).toUTF8.data.toList = a.toUTF8.data.toList ++ b.toUTF8.data.toList :=
  ByteArray.toList_data_append

theorem digits_succ (x n : Nat) : (hexDigits x (n+1)).toUTF8.data.toList =
    ascii (nibble x n) :: (hexDigits x n).toUTF8.data.toList := by
  unfold hexDigits
  rw [List.range_succ,List.reverse_append,List.map_append,String.ofList_append,append_bytes]
  rw [show (String.ofList (([n].reverse).map fun i =>
      let d := x >>> (4*i) &&& 15
      Char.ofNat (if d < 10 then d+48 else d+87))).toUTF8.data.toList =
        [ascii (nibble x n)] from char_bytes (nibble_lt x n)]
  rfl

theorem digits_length (x n : Nat) : (hexDigits x n).toUTF8.data.toList.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digits_succ,List.length_cons,ih]

def macBytes (bs : List UInt8) : List UInt8 :=
  bs.flatMap fun b => (hexDigits b.toNat 2).toUTF8.data.toList

theorem mac_cons (b : UInt8) (bs : List UInt8) :
    macBytes (b :: bs) = (hexDigits b.toNat 2).toUTF8.data.toList ++ macBytes bs := rfl

theorem macBytes_length (bs : List UInt8) : (macBytes bs).length = 2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [mac_cons,List.length_append,digits_length,ih,List.length_cons]; omega

theorem mac_bytes (m : MacAddr) :
    (hexMac m).toUTF8.data.toList = macBytes m.toBytes.data.toList := by
  unfold hexMac
  generalize m.toBytes.data.toList = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,String.join_cons,append_bytes,ih,mac_cons]

theorem mac_length (m : MacAddr) : (hexMac m).toUTF8.data.toList.length = 12 := by
  rw [mac_bytes,macBytes_length]
  rfl

end Kernel.Proofs.Direct.Console.Hex
