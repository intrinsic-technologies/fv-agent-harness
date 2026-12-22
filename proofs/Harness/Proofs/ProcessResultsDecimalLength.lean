import Harness.Proofs.ProcessResultsLibrary
import Harness.Spec.Service.Http

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness (literal)
open ServiceElf.Http (decimal decimal_length)

private theorem append (a b : String) : literal (a ++ b) = literal a ++ literal b :=
  ByteArray.toList_data_append (l := a.toUTF8) (l' := b.toUTF8)

private theorem single {n : Nat} (small : n < 10) :
    literal n.repr = [(48 + n).toUInt8] :=
  (show ∀ i : Fin 10, literal i.val.repr = [(48 + i.val).toUInt8] by decide +kernel)
    ⟨n,small⟩

theorem bytes (n : Nat) : literal (toString n) = decimal n := by
  rw [Nat.toString_eq_repr]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decimal]
    split
    · exact single (by assumption)
    · rw [Nat.repr_eq_repr_append_repr (by omega),append,ih (n/10) (by omega),
        single (n := n%10) (by omega)]

theorem unsignedLength (v : Word) : (literal (toString v.toNat)).length ≤ 20 := by
  rw [bytes]
  exact decimal_length (by decide) (by omega)

theorem nonnegative {v : Word} (h : v.msb = false) :
    literal (toString v.toInt) = decimal v.toNat := by
  rw [Int.toString_eq_repr,Int.repr_eq_ite,BitVec.toInt_eq_toNat_of_msb h,
    ite_eq_left (by omega),Int.toNat_natCast]
  exact bytes _

theorem negative {v : Word} (h : v.msb = true) :
    literal (toString v.toInt) = [45] ++ decimal (-v).toNat := by
  have neg := BitVec.toInt_neg_of_msb_true h
  rw [Int.toString_eq_repr,Int.repr_eq_ite,ite_eq_right (by omega),append,
    BitVec.toInt_eq_neg_toNat_neg_of_msb_true h,Int.neg_neg,Int.toNat_natCast,
    ← Nat.toString_eq_repr,bytes]
  rfl

theorem signedLength (v : Word) : (literal (toString v.toInt)).length ≤ 20 := by
  cases h : v.msb with
  | false =>
    rw [nonnegative h]
    exact decimal_length (by decide) (by omega)
  | true =>
    rw [negative h,List.length_append,List.length_singleton]
    have mag : (-v).toNat < 10^19 := by
      rw [BitVec.msb_eq_decide,decide_eq_true_eq] at h
      rw [BitVec.toNat_neg]
      omega
    have := decimal_length (by decide) mag
    omega

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
