import Harness.Proofs.SpecSupport.Network.TCP.Header

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable (cfg : FilterConfig) (h : Stamp) (b : Bytes)

private theorem address_sum (n : Nat) (last : Bytes) :
    let f := buffer (link cfg h n ++ last)
    (loadBe16 f 26).toUInt32 + (loadBe16 f 28).toUInt32 +
      (loadBe16 f 30).toUInt32 + (loadBe16 f 32).toUInt32 =
      (total (addresses cfg)).toUInt32 := by
  simp only [loadBe16,byte,link,ethernet,mac,ip,insert,ipStart,
    addresses,checksum,be32,be16,List.cons_append,List.nil_append,Nat.reduceAdd,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  simp only [total,Nat.add_zero,Nat.toUInt32,UInt32.ofNat_add,UInt32.ofNat_uInt16ToNat,
    two,UInt32.add_assoc]

theorem packet_tcp (fits : h.size b ≤ 1480) :
    tcpChecksumValid (packet cfg h b) (h.size b) = true := by
  let n := h.size b
  have pseu : total (pseudo cfg n) = total (addresses cfg) + 6 + n := by
    rw [pseudo,total_append _ _ (by simp),total_append _ _ (by simp),total_be16,
      Nat.mod_eq_of_lt (by unfold n; omega : n < 65536)]
    rfl
  have bound : (pseudo cfg n).length + (tcpStart cfg h).length + 2 +
      (tcpEnd h b).length ≤ 1514 := by
    rw [pseudo_len,tcp_start_len,tcp_end_len]
    unfold Stamp.size at fits
    omega
  have valid := checksum_valid (link cfg h n) (pseudo cfg n) (tcpStart cfg h)
    (tcpEnd h b) [] (by simp) (by simp) bound
  change csumFold (csumAddBytes (total (pseudo cfg n)).toUInt32
    (buffer (link cfg h n ++ tcp cfg h b ++ [])) (link cfg h n).length
    (tcp cfg h b).length) = 0 at valid
  rw [List.append_nil,link_len,tcp_len,pseu] at valid
  simp only [Nat.toUInt32,UInt32.ofNat_add] at valid
  simp only [tcpChecksumValid,packet,address_sum]
  exact beq_iff_eq.mpr valid

theorem allowed (fits : h.size b ≤ 1480) :
    allowedEgressFrame cfg (packet cfg h b) = true := by
  have ipGood : ipv4HeaderChecksumValid (packet cfg h b) = true := packet_ip cfg h _ _
  obtain ⟨mac1,mac2,eth,version,len,df,protocol,src,dst⟩ := read_ip cfg h (h.size b) (tcp cfg h b)
  obtain ⟨_,port,_,_,offset,_,_⟩ := read_tcp cfg h b
  have n : (loadBe16 (packet cfg h b) 16).toNat = 20 + h.size b := by
    rw [packet,len]
    exact Nat.mod_eq_of_lt (by omega : 20 + h.size b < 65536)
  have size : 20 ≤ h.size b := by unfold Stamp.size; omega
  have lo := (data_offset h).1
  have hi : 4 * (h.offset >>> 4).toNat ≤ h.size b := by
    rw [(data_offset h).2]
    exact Nat.le_add_right _ _
  have endLen : 20 + h.size b - 20 = h.size b := by omega
  simp only [allowedEgressFrame,allowedPacket,n,endLen,packet_size,ipGood,port,offset,
    packet_tcp _ _ _ fits,beq_self_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  simp only [packet,mac1,mac2,eth,version,df,protocol,src,dst,beq_self_eq_true,
    show (0x4000 : UInt16) &&& (0x3fff : UInt16) = 0 by decide,and_true,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,lo⟩,hi⟩

end JobChannel.Network.TCP
