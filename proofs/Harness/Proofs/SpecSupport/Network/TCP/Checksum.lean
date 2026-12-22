import Harness.Proofs.SpecSupport.Network.TCP.Sum

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

theorem computed (bs : Bytes) :
    checksum bs = be16 (csumFold (total bs).toUInt32).toNat := by
  have eq := accumulate [] bs [] 0
  simp only [List.nil_append,List.append_nil,List.length_nil,UInt32.zero_add] at eq
  exact congrArg (fun a : UInt32 => be16 (csumFold a).toNat) eq

@[simp] theorem checksum_size (bs : Bytes) : (checksum bs).length = 2 := by
  simp only [checksum,be16,List.length_cons,List.length_nil]

theorem value (bs : Bytes) :
    total (checksum bs) = (csumFold (total bs).toUInt32).toNat := by
  rw [computed,total_be16,Nat.mod_eq_of_lt (UInt16.toNat_lt _)]

def insert (pseudo part rest : Bytes) : Bytes :=
  part ++ checksum (pseudo ++ part ++ [0,0] ++ rest) ++ rest

theorem sum_insert (pseudo part rest : Bytes)
    (p : pseudo.length % 2 = 0) (q : part.length % 2 = 0) :
    let n := total (pseudo ++ part ++ [0,0] ++ rest)
    total pseudo + total (insert pseudo part rest) = n + (csumFold n.toUInt32).toNat := by
  let h := pseudo ++ part ++ [0,0] ++ rest
  have length : (part ++ checksum h).length % 2 = 0 := by simp; omega
  have parts : (pseudo ++ part).length % 2 = 0 := by simp; omega
  have mid : (pseudo ++ part ++ [0,0]).length % 2 = 0 := by
    rw [List.length_append]; simp; omega
  have eq : total h = total pseudo + total part + total rest := by
    unfold h
    rw [total_append _ _ mid,total_append _ _ parts,total_append _ _ p,
      show total [0,0] = 0 by rfl,Nat.add_zero]
  change total pseudo + total ((part ++ checksum h) ++ rest) = total h + _
  rw [total_append _ _ length,total_append _ _ q,value]
  change _ = total h + (csumFold (total h).toUInt32).toNat
  omega

theorem checksum_valid (pre pseudo part rest trailing : Bytes)
    (p : pseudo.length % 2 = 0) (q : part.length % 2 = 0)
    (bound : pseudo.length + part.length + 2 + rest.length ≤ 1514) :
    let sectionBytes := insert pseudo part rest
    csumFold (csumAddBytes (total pseudo).toUInt32
      (buffer (pre ++ sectionBytes ++ trailing)) pre.length sectionBytes.length) = 0 := by
  dsimp only
  rw [accumulate,← UInt32.ofNat_add, sum_insert _ _ _ p q]
  apply cleared
  refine Nat.le_trans (total_bound _) (Nat.mul_le_mul_right _ ?_)
  simpa only [List.length_append,List.length_cons,List.length_nil] using bound

end JobChannel.Network.TCP
