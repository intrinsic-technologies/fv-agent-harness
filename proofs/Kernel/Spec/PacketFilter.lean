namespace Kernel.Spec.PacketFilter

structure MacAddr where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  deriving DecidableEq, Repr

def zeroMac : MacAddr := ⟨0, 0, 0, 0, 0, 0⟩

def MacAddr.toBytes (m : MacAddr) : ByteArray :=
  ⟨#[m.b0, m.b1, m.b2, m.b3, m.b4, m.b5]⟩

/-- Bit 0 of the first byte is the multicast bit. -/
def MacAddr.isValidUnicast (m : MacAddr) : Bool :=
  m != zeroMac && m.b0 &&& 1 == 0

structure FilterConfig where
  nextHopMac   : MacAddr
  nicMac       : MacAddr
  localIpBe    : UInt32
  providerIpBe : UInt32
  providerPort : UInt16
  deriving DecidableEq, Repr

inductive PacketDirection where
  | egress
  | ingress
  deriving DecidableEq, Repr

@[inline] def byteAt (frame : ByteArray) (i : Nat) : UInt8 :=
  if h : i < frame.size then frame.get i h else 0

@[inline] def loadBe16 (frame : ByteArray) (off : Nat) : UInt16 :=
  ((byteAt frame off).toUInt16 <<< 8) ||| (byteAt frame (off + 1)).toUInt16

@[inline] def loadBe32 (frame : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt frame off).toUInt32 <<< 24) |||
  ((byteAt frame (off + 1)).toUInt32 <<< 16) |||
  ((byteAt frame (off + 2)).toUInt32 <<< 8) |||
  (byteAt frame (off + 3)).toUInt32

def macMatchesAt (frame : ByteArray) (off : Nat) (mac : MacAddr) : Bool :=
  byteAt frame off == mac.b0 &&
  byteAt frame (off + 1) == mac.b1 &&
  byteAt frame (off + 2) == mac.b2 &&
  byteAt frame (off + 3) == mac.b3 &&
  byteAt frame (off + 4) == mac.b4 &&
  byteAt frame (off + 5) == mac.b5

def csumAddPairs (frame : ByteArray) (off : Nat) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | k + 1, acc =>
    csumAddPairs frame (off + 2) k (acc + (loadBe16 frame off).toUInt32)

def csumAddBytes (sum : UInt32) (frame : ByteArray) (off len : Nat) : UInt32 :=
  let pairs := len / 2
  let s := csumAddPairs frame off pairs sum
  if len % 2 == 1 then
    s + ((byteAt frame (off + 2 * pairs)).toUInt32 <<< 8)
  else
    s

def csumFold (sum : UInt32) : UInt16 :=
  let mask : UInt32 := 0xFFFF
  let s1 : UInt32 := (sum &&& mask) + (sum >>> 16)
  let s2 : UInt32 := (s1 &&& mask) + (s1 >>> 16)
  ~~~s2.toUInt16

def ipv4HeaderChecksumValid (frame : ByteArray) : Bool :=
  csumFold (csumAddBytes 0 frame 14 20) == 0

def tcpChecksumValid (frame : ByteArray) (tcpLen : Nat) : Bool :=
  let pseudo : UInt32 :=
    (loadBe16 frame 26).toUInt32 +
    (loadBe16 frame 28).toUInt32 +
    (loadBe16 frame 30).toUInt32 +
    (loadBe16 frame 32).toUInt32 +
    (6 : UInt32) +
    tcpLen.toUInt32
  csumFold (csumAddBytes pseudo frame 34 tcpLen) == 0

/-- `frame` has no FCS; an egress frame is also before Ethernet padding. `0x0800` is IPv4, `0x45`
is version 4 with `IHL = 5`, `flagsFrag &&& 0x3FFF = 0` means not fragmented, and protocol `6` is TCP. The TCP
source port is at offset 34 and the destination port at offset 36. -/
def allowedPacket (dir : PacketDirection) (cfg : FilterConfig) (frame : ByteArray) : Bool :=
  let totalLen := (loadBe16 frame 16).toNat
  let tcpLen := totalLen - 20
  let dataOff := (byteAt frame 46 >>> 4).toNat
  let dstMac := match dir with | .egress => cfg.nextHopMac | .ingress => cfg.nicMac
  let srcMac := match dir with | .egress => cfg.nicMac     | .ingress => cfg.nextHopMac
  let srcIp  := match dir with | .egress => cfg.localIpBe  | .ingress => cfg.providerIpBe
  let dstIp  := match dir with | .egress => cfg.providerIpBe | .ingress => cfg.localIpBe
  let portOff := match dir with | .egress => 36 | .ingress => 34
  let sizeOk := match dir with
    | .egress  => 14 + totalLen == frame.size
    | .ingress => decide (14 + totalLen ≤ frame.size)
  decide (54 ≤ frame.size) &&
  decide (frame.size ≤ 1514) &&
  macMatchesAt frame 0 dstMac &&
  macMatchesAt frame 6 srcMac &&
  (loadBe16 frame 12 == 0x0800) &&
  (byteAt frame 14 == 0x45) &&
  decide (40 ≤ totalLen) &&
  sizeOk &&
  ((loadBe16 frame 20 &&& (0x3FFF : UInt16)) == 0) &&
  (byteAt frame 23 == 6) &&
  (loadBe32 frame 26 == srcIp) &&
  (loadBe32 frame 30 == dstIp) &&
  ipv4HeaderChecksumValid frame &&
  decide (5 ≤ dataOff) &&
  decide (4 * dataOff ≤ tcpLen) &&
  (loadBe16 frame portOff == cfg.providerPort) &&
  tcpChecksumValid frame tcpLen

def allowedEgressFrame (cfg : FilterConfig) (frame : ByteArray) : Bool :=
  allowedPacket .egress cfg frame

def allowedIngressFrame (cfg : FilterConfig) (frame : ByteArray) : Bool :=
  allowedPacket .ingress cfg frame

theorem allowedEgressFrame_spec {cfg : FilterConfig} {frame : ByteArray}
    (h : allowedEgressFrame cfg frame = true) :
    54 ≤ frame.size ∧
    frame.size ≤ 1514 ∧
    macMatchesAt frame 0 cfg.nextHopMac = true ∧
    macMatchesAt frame 6 cfg.nicMac = true ∧
    loadBe16 frame 12 = 0x0800 ∧
    byteAt frame 14 = 0x45 ∧
    40 ≤ (loadBe16 frame 16).toNat ∧
    14 + (loadBe16 frame 16).toNat = frame.size ∧
    (loadBe16 frame 20 &&& (0x3FFF : UInt16)) = 0 ∧
    byteAt frame 23 = 6 ∧
    loadBe32 frame 26 = cfg.localIpBe ∧
    loadBe32 frame 30 = cfg.providerIpBe ∧
    ipv4HeaderChecksumValid frame = true ∧
    5 ≤ (byteAt frame 46 >>> 4).toNat ∧
    4 * (byteAt frame 46 >>> 4).toNat ≤ (loadBe16 frame 16).toNat - 20 ∧
    loadBe16 frame 36 = cfg.providerPort ∧
    tcpChecksumValid frame ((loadBe16 frame 16).toNat - 20) = true := by
  unfold allowedEgressFrame allowedPacket at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

end Kernel.Spec.PacketFilter
