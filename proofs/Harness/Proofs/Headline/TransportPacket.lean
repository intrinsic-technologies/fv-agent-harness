import Harness.Proofs.Headline.TransportChecksum

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Harness.Proofs.Headline.Transport

open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture
open Kernel.Spec.PacketFilter Harness.Spec.Headline

private theorem sum_bytes (x : UInt16) :
    [(x >>> 8).toUInt8,x.toUInt8] = be16 x.toNat := by
  have high : (x >>> 8).toUInt8 = (x.toNat / 256).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [high]
  rfl

private theorem put_checksum (pre tail : Bytes) (sum : UInt16) (len : pre.length = 50) :
    (pre ++ [0,0] ++ tail).mapIdx (fun i b =>
      if i = 50 then (sum >>> 8).toUInt8 else if i = 51 then sum.toUInt8 else b) =
    pre ++ be16 sum.toNat ++ tail := by
  let set := fun (i : Nat) (b : UInt8) =>
    if i = 50 then (sum >>> 8).toUInt8 else if i = 51 then sum.toUInt8 else b
  have first : pre.mapIdx set = pre := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_mapIdx]
      simp only [set,ite_eq_right (show i ≠ 50 by omega),ite_eq_right (show i ≠ 51 by omega)]
  have last : tail.mapIdx (fun i => set (i + 52)) = tail := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_mapIdx]
      simp only [set,ite_eq_right (show i + 52 ≠ 50 by omega),
        ite_eq_right (show i + 52 ≠ 51 by omega)]
  change (pre ++ [0,0] ++ tail).mapIdx set = _
  rw [List.mapIdx_append,List.mapIdx_append,first,
    show (pre ++ ([0,0] : Bytes)).length = 52 by simp [len],last,len,← sum_bytes]
  rfl

private theorem address_words (cfg : FilterConfig) (h : Stamp) (n : Nat) (last : Bytes) :
    let f := buffer (link cfg h n ++ last)
    (loadBe16 f 26).toUInt32 + (loadBe16 f 28).toUInt32 +
      (loadBe16 f 30).toUInt32 + (loadBe16 f 32).toUInt32 =
      (total (addresses cfg)).toUInt32 := by
  simp only [loadBe16,byte,link,ethernet,mac,ip,JobChannel.Network.TCP.insert,ipStart,
    addresses,checksum,be32,be16,List.cons_append,List.nil_append,Nat.reduceAdd,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  simp only [total,Nat.add_zero,Nat.toUInt32,UInt32.ofNat_add,UInt32.ofNat_uInt16ToNat,
    two,UInt32.add_assoc]

def blankSegment (cfg : FilterConfig) (h : Stamp) (b : Bytes) :=
  tcpStart cfg h ++ [0,0] ++ tcpEnd h b

theorem blank_length (cfg : FilterConfig) (h : Stamp) (b : Bytes) :
    (blankSegment cfg h b).length = h.size b := by
  simp [blankSegment,Stamp.size]
  omega

theorem fix_packet (cfg : FilterConfig) (h : Stamp) (b : Bytes) (fits : h.size b ≤ 1480) :
    fixTcpChecksum (buffer (link cfg h (h.size b) ++ blankSegment cfg h b)) =
      packet cfg h b := by
  let n := h.size b
  let pre := link cfg h n
  let blank := blankSegment cfg h b
  have len : (pre ++ tcpStart cfg h).length = 50 := by simp [pre]
  have eq := checksum_eq pre (pseudo cfg n) blank [] (by simp)
  rw [List.append_nil, show pre.length = 34 from link_len _ _ _,
    show blank.length = n from blank_length _ _ _] at eq
  have pseudoEq : (total (pseudo cfg n)).toUInt32 =
      (total (addresses cfg)).toUInt32 + 6 + n.toUInt32 := by
    rw [pseudo_sum cfg n fits]
    simp only [Nat.toUInt32,UInt32.ofNat_add]
    rfl
  rw [pseudoEq] at eq
  change fixTcpChecksum (buffer (pre ++ blank)) = buffer (pre ++ tcp cfg h b)
  have bytes : pre ++ blank = pre ++ tcpStart cfg h ++ [0,0] ++ tcpEnd h b := by
    simp only [blank, blankSegment, List.append_assoc]
  have size : (buffer (pre ++ blank)).size - 34 = n := by
    simp [pre, blank, blank_length, n]
  unfold fixTcpChecksum
  rw [size, address_words cfg h n blank, buffer_data]
  let sum := csumFold (csumAddBytes ((total (addresses cfg)).toUInt32 + 6 + n.toUInt32)
    (buffer (pre ++ blank)) 34 n)
  change buffer ((pre ++ blank).mapIdx (fun i b =>
    if i = 50 then (sum >>> 8).toUInt8 else if i = 51 then sum.toUInt8 else b)) = _
  rw [bytes]
  unfold sum
  rw [put_checksum _ _ _ len, ← eq]
  simp only [tcp, JobChannel.Network.TCP.insert, blank, blankSegment, n, List.append_assoc]

end Harness.Proofs.Headline.Transport
