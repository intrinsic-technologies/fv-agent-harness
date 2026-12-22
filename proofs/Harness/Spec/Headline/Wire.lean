import Harness.Spec.Headline.Run
import Harness.Spec.Service.Observable
import Harness.Spec.Channel.DirectPrivacy

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
namespace Harness.Spec.Headline

open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open JobChannel.HTTPS.Agent
open JobChannel.Direct (counted distance)

/-- There are no timestamps, empty steps, incoming frames or relative ordering against
arrivals in this view. -/
def wire (r : KernelRun) (t : Nat) : List ByteArray :=
  prefixEvents (fun j => (r.obs j).txFrames) t

/-- For the fixed Ethernet and IPv4 headers of `allowedPacket`, TCP begins at byte
34 and its data offset is the high nibble of byte 46. Bytes 50 and 51 are the TCP checksum. -/
def frameLayout (f : ByteArray) : List (Option UInt8) :=
  let dataStart := 34 + 4 * (byteAt f 46 >>> 4).toNat
  f.data.toList.mapIdx fun i b =>
    if i = 50 ∨ i = 51 ∨ dataStart ≤ i then none else some b

def trafficPattern (frames : List ByteArray) := frames.map frameLayout

abbrev TrafficPattern := List (List (Option UInt8))
abbrev TransportStreams := List JobChannel.Bytes

/-- `net_connect` has one connection at a time. `first` is the sequence number of data
byte zero, one past the SYN. `count` includes the opening currently in progress. -/
structure TcpCursor where
  count : Nat := 0
  first : UInt32 := 0
  source : UInt16 := 0
  wasSyn : Bool := false

/-- As in `send_seg`, the TCP checksum field is zero when summing. The last odd byte is padded. -/
def fixTcpChecksum (f : ByteArray) : ByteArray :=
  let n := f.size - 34
  let pseudo : UInt32 :=
    (loadBe16 f 26).toUInt32 + (loadBe16 f 28).toUInt32 +
    (loadBe16 f 30).toUInt32 + (loadBe16 f 32).toUInt32 + 6 + n.toUInt32
  let sum := csumFold (csumAddBytes pseudo f 34 n)
  ⟨(f.data.toList.mapIdx fun i b =>
    if i = 50 then (sum >>> 8).toUInt8 else if i = 51 then sum.toUInt8 else b).toArray⟩

def assembleFrame (transport : TransportStreams) (cursor : TcpCursor)
    (row : List (Option UInt8)) : Option (TcpCursor × ByteArray) := do
  let clear := row.map fun b => b.getD 0
  let f : ByteArray := ⟨clear.toArray⟩
  let start := 34 + 4 * (byteAt f 46 >>> 4).toNat
  guard (54 ≤ start ∧ start ≤ row.length)
  let size := row.length - start
  let syn := byteAt f 47 &&& 2 != 0
  let seq := loadBe32 f 38
  let port := loadBe16 f 34
  let next : TcpCursor := if syn && !cursor.wasSyn then
      ⟨cursor.count + 1, seq + 1, port, true⟩
    else { cursor with wasSyn := syn }
  guard (next.count > 0 ∧ port = next.source)
  if syn then guard (size = 0 ∧ next.first = seq + 1)
  let payload ← if size = 0 then some [] else do
    let stream ← transport[next.count - 1]?
    let offset := (seq - next.first).toNat
    guard (offset + size ≤ stream.length)
    pure ((stream.drop offset).take size)
  pure (next, fixTcpChecksum ⟨(clear.take start ++ payload).toArray⟩)

def assembleFrom (transport : TransportStreams) (cursor : TcpCursor) :
    TrafficPattern → Option (List ByteArray)
  | [] => some []
  | row :: more => do
    let (next, frame) ← assembleFrame transport cursor row
    let tail ← assembleFrom transport next more
    pure (frame :: tail)

def assemble (pattern : TrafficPattern) (transport : TransportStreams) : Option (List ByteArray) :=
  assembleFrom transport {} pattern

/-- Callback buffers already offered by Mbed TLS. -/
def transportAt (r : KernelRun) (t : Nat) : TransportStreams :=
  let k := userStart r t
  tlsTransportOut r k (t - k)

def WireFromTls (r : KernelRun) (t : Nat) : Prop :=
  assemble (trafficPattern (wire r t)) (transportAt r t) = some (wire r t)

abbrev TlsSimulator (ρ : Type) := ρ → TrafficPattern → TransportStreams

abbrev WireObserver := List ByteArray → Bool
abbrev TransportObserver := TrafficPattern → TransportStreams → Bool

def transportTest (test : WireObserver) : TransportObserver :=
  fun pattern streams => test ((assemble pattern streams).getD [])

variable {ρ : Type}

/-- Measured in positive test counts on a finite sample. A small bound on this cost
is an external security assumption. -/
def tlsCost (coins : List ρ) (sim : TlsSimulator ρ) (test : TransportObserver)
    (runs : ρ → KernelRun) (t : Nat) : Nat :=
  let pattern := fun z => trafficPattern (wire (runs z) t)
  distance coins (fun z => test (pattern z) (transportAt (runs z) t))
    (fun z => test (pattern z) (sim z (pattern z)))

def patternDifferences (coins : List ρ) (left right : ρ → KernelRun) (t : Nat) : Nat :=
  counted coins fun z =>
    decide (trafficPattern (wire (left z) t) ≠ trafficPattern (wire (right z) t))

def WirePrivacy (coins : List ρ) (left right : ρ → KernelRun) (t : Nat) : Prop :=
  ∀ (sim : TlsSimulator ρ) (test : WireObserver),
    let advantage := distance coins (fun z => test (wire (left z) t))
      (fun z => test (wire (right z) t))
    let cost := tlsCost coins sim (transportTest test) left t +
      tlsCost coins sim (transportTest test) right t
    advantage ≤ cost + patternDifferences coins left right t ∧
    ((∀ z ∈ coins, trafficPattern (wire (left z) t) = trafficPattern (wire (right z) t)) →
      advantage ≤ cost)

end Harness.Spec.Headline
