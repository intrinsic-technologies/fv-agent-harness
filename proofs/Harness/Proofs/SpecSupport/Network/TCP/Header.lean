import Harness.Proofs.SpecSupport.Network.TCP.Packet

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem dec16 (x : Nat) :
    ((x / 256).toUInt8.toUInt16 <<< 8 ||| x.toUInt8.toUInt16) = x.toUInt16 := by
  simpa [loadBe16,byte,be16] using read_16 [] x []

private theorem dec32 (x : Nat) :
    ((x / 65536 / 256).toUInt8.toUInt32 <<< 24 ||| (x/65536).toUInt8.toUInt32 <<< 16 |||
      (x/256).toUInt8.toUInt32 <<< 8 ||| x.toUInt8.toUInt32) = x.toUInt32 := by
  simpa [loadBe32,byte,be32,be16] using read_32 [] x []

variable (cfg : FilterConfig) (h : Stamp) (n : Nat) (tail : Bytes)

theorem read_ip :
    let f := buffer (link cfg h n ++ tail)
    macMatchesAt f 0 cfg.nextHopMac = true ∧ macMatchesAt f 6 cfg.nicMac = true ∧
    loadBe16 f 12 = 0x0800 ∧ byteAt f 14 = 0x45 ∧ loadBe16 f 16 = (20+n).toUInt16 ∧
    loadBe16 f 20 = 0x4000 ∧ byteAt f 23 = 6 ∧
    loadBe32 f 26 = cfg.localIpBe ∧ loadBe32 f 30 = cfg.providerIpBe := by
  simp only [macMatchesAt,loadBe16,loadBe32,byte,link,ethernet,mac,ip,insert,ipStart,
    addresses,checksum,be32,be16,List.cons_append,List.nil_append,Nat.reduceAdd,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,beq_self_eq_true,Bool.and_self,dec16,dec32]
  simp

theorem read_tcp (b : Bytes) :
    let f := packet cfg h b
    loadBe16 f 34 = h.port ∧ loadBe16 f 36 = cfg.providerPort ∧
      loadBe32 f 38 = h.seq.toUInt32 ∧ loadBe32 f 42 = h.ack.toUInt32 ∧
      byteAt f 46 = h.offset ∧ byteAt f 47 = h.flags ∧ loadBe16 f 48 = h.window := by
  simp only [loadBe16,loadBe32,byte,packet,link,ethernet,mac,ip,insert,ipStart,tcp,
    tcpStart,addresses,checksum,be32,be16,List.cons_append,List.nil_append,Nat.reduceAdd,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,dec16,dec32]
  simp

end JobChannel.Network.TCP
