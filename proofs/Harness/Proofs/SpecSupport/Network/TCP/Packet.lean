import Harness.Proofs.SpecSupport.Network.TCP.Checksum

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

structure Stamp where
  port : UInt16
  id : Nat
  seq : Nat
  ack : Nat
  flags : UInt8
  window : UInt16
  deriving Repr, DecidableEq

def Stamp.syn (h : Stamp) := h.flags &&& 2 != 0
def Stamp.options (h : Stamp) : Bytes := if h.syn then [2,4,5,180] else []
def Stamp.offset (h : Stamp) : UInt8 := if h.syn then 0x60 else 0x50
def Stamp.size (h : Stamp) (b : Bytes) := 20 + h.options.length + b.length

def ethernet (cfg : FilterConfig) := mac cfg.nextHopMac ++ mac cfg.nicMac ++ [8,0]
def addresses (cfg : FilterConfig) := be32 cfg.localIpBe.toNat ++ be32 cfg.providerIpBe.toNat
def ipStart (h : Stamp) (n : Nat) : Bytes :=
  [0x45,0] ++ be16 (20+n) ++ be16 h.id ++ [64,0,64,6]
def ip (cfg : FilterConfig) (h : Stamp) (n : Nat) :=
  insert [] (ipStart h n) (addresses cfg)
def pseudo (cfg : FilterConfig) (n : Nat) := addresses cfg ++ [0,6] ++ be16 n

def tcpStart (cfg : FilterConfig) (h : Stamp) :=
  be16 h.port.toNat ++ be16 cfg.providerPort.toNat ++ be32 h.seq ++ be32 h.ack ++
    [h.offset,h.flags] ++ be16 h.window.toNat

def tcpEnd (h : Stamp) (b : Bytes) : Bytes := [0,0] ++ h.options ++ b
def tcp (cfg : FilterConfig) (h : Stamp) (b : Bytes) :=
  insert (pseudo cfg (h.size b)) (tcpStart cfg h) (tcpEnd h b)

def link (cfg : FilterConfig) (h : Stamp) (n : Nat) := ethernet cfg ++ ip cfg h n
def packet (cfg : FilterConfig) (h : Stamp) (b : Bytes) :=
  buffer (link cfg h (h.size b) ++ tcp cfg h b)

variable (cfg : FilterConfig) (h : Stamp) (n : Nat) (b : Bytes)

@[simp] theorem eth_len : (ethernet cfg).length = 14 := by
  simp [ethernet,mac]

@[simp] theorem addr_len : (addresses cfg).length = 8 := by
  simp [addresses,be32,be16]

@[simp] theorem ip_start_len : (ipStart h n).length = 10 := by
  simp [ipStart,be16]

@[simp] theorem pseudo_len : (pseudo cfg n).length = 12 := by
  simp [pseudo,be16]

@[simp] theorem ip_len : (ip cfg h n).length = 20 := by
  simp [ip,insert]

@[simp] theorem link_len : (link cfg h n).length = 34 := by
  simp [link]

@[simp] theorem tcp_start_len : (tcpStart cfg h).length = 16 := by
  simp [tcpStart,be32,be16]

@[simp] theorem tcp_end_len : (tcpEnd h b).length = 2 + h.options.length + b.length := by
  simp [tcpEnd]
  omega

@[simp] theorem tcp_len : (tcp cfg h b).length = h.size b := by
  simp [tcp,insert,Stamp.size]
  omega

@[simp] theorem packet_size : (packet cfg h b).size = 34 + h.size b := by
  simp [packet]

theorem data_offset :
    5 ≤ (h.offset >>> 4).toNat ∧ 4 * (h.offset >>> 4).toNat = 20 + h.options.length := by
  unfold Stamp.offset Stamp.options
  cases h.syn <;> decide

theorem packet_ip (tail : Bytes) :
    ipv4HeaderChecksumValid (buffer (link cfg h n ++ tail)) = true := by
  have ok := checksum_valid (ethernet cfg) [] (ipStart h n) (addresses cfg) tail
    (by decide) (by simp) (by simp)
  change csumFold (csumAddBytes 0 (buffer (link cfg h n ++ tail)) (ethernet cfg).length
    (ip cfg h n).length) = 0 at ok
  rw [eth_len,ip_len] at ok
  exact beq_iff_eq.mpr ok

end JobChannel.Network.TCP
