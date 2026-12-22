import Harness.Proofs.SpecSupport.Network.Core
import Harness.Spec.Channel.Harness.Circuit

set_option autoImplicit false
namespace JobChannel.Network.Fixture
open Kernel.Spec.PacketFilter

structure Seed where
  port : UInt16
  sequence : UInt32
  deriving DecidableEq, Repr

def be16 (n : Nat) : Bytes := [(n / 256).toUInt8,n.toUInt8]
def be32 (n : Nat) : Bytes := be16 (n/65536) ++ be16 n

def mac (x : MacAddr) : Bytes := [x.b0,x.b1,x.b2,x.b3,x.b4,x.b5]

def checksum (b : Bytes) : Bytes :=
  be16 (csumFold (csumAddBytes 0 ⟨b.toArray⟩ 0 b.length)).toNat

structure Packet where
  fromGuest : Bool
  bytes : Bytes

def frame (s : Seed) (outgoing : Bool) (id seq ack : Nat) (flags : UInt8) (data : Bytes) : Packet :=
  let network := be32 fixture.localIpBe.toNat
  let peer := be32 fixture.providerIpBe.toNat
  let ep := be16 s.port.toNat
  let service := be16 fixture.providerPort.toNat
  let src := mac fixture.nicMac
  let dst := mac fixture.nextHopMac
  let addresses := if outgoing then network ++ peer else peer ++ network
  let ports := if outgoing then ep ++ service else service ++ ep
  let ether := (if outgoing then dst ++ src else src ++ dst) ++ [8,0]
  let opt : Bytes := if flags &&& 2 != 0 then [2,4,5,180] else []
  let size := 20 + opt.length + data.length
  let ip := [0x45,0] ++ be16 (20+size) ++ be16 id ++ [64,0,64,6]
  let ipCheck := checksum (ip ++ [0,0] ++ addresses)
  let tcp := ports ++ be32 seq ++ be32 ack ++
    [(if opt.isEmpty then 0x50 else 0x60),flags,64,0]
  let rest := [0,0] ++ opt ++ data
  let pseudo := addresses ++ [0,6] ++ be16 size
  let check := checksum (pseudo ++ tcp ++ [0,0] ++ rest)
  ⟨outgoing,ether ++ ip ++ ipCheck ++ addresses ++ tcp ++ check ++ rest⟩

def sizes (n width : Nat) :=
  List.replicate (n/width) width ++ (if n%width = 0 then [] else [n%width])

def outbound := (List.replicate 4 (sizes 16384 1460)).flatten ++ [26]
def inbound := sizes 16410 1103

def splitBytes : List Nat → Bytes → List Bytes
  | [], _ => []
  | n :: ns, b => b.take n :: splitBytes ns (b.drop n)

def requestPackets (s : Seed) (ack : Nat) : Nat → Nat → List Bytes → List Packet
  | _,_,[] => []
  | ip,seq,b :: bs =>
    let next := seq + b.length
    frame s true ip seq ack 24 b ::
      if bs.isEmpty then []
      else frame s false 0 ack next 16 [] :: requestPackets s ack (ip+1) next bs

def replyPackets (s : Seed) (seq : Nat) : Nat → Nat → List Bytes → List Packet
  | _,_,[] => []
  | ip,ack,b :: bs =>
    let next := ack + b.length
    frame s false 0 ack seq 24 b ::
      frame s true ip seq next 16 [] :: replyPackets s seq (ip+1) next bs

def turns (s : Seed) : Nat → Nat → Nat → List Bytes → List Packet
  | ip,seq,ack,[] => [frame s true ip seq ack 17 []]
  | ip,seq,ack,[q] => requestPackets s ack ip seq (splitBytes outbound q)
  | ip,seq,ack,q :: a :: cells =>
    let requests := splitBytes outbound q
    let answers := splitBytes inbound a
    let next := seq + q.length
    let i := ip + requests.length
    requestPackets s ack ip seq requests ++ replyPackets s next i ack answers ++
      turns s (i+answers.length) next (ack+a.length) cells

end JobChannel.Network.Fixture
