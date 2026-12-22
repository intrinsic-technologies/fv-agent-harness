import Harness.Proofs.Headline.TransportQueue
import Harness.Proofs.Headline.Transport

set_option autoImplicit false
namespace Harness.Proofs.Headline.Transport

open Harness.Spec.Headline Kernel.Spec.PacketFilter
open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture

inductive Phase where
  | idle | opening | sentSyn | online
  deriving DecidableEq, Repr

structure Socket where
  phase : Phase := .idle
  seed : Seed := ⟨0,0⟩
  q : Queue := Queue.start 1
  prior : TransportStreams := []
  input : Bytes := []
  frames : List ByteArray := []

def Socket.streams (s : Socket) : TransportStreams :=
  if s.phase = .idle then s.prior else s.prior ++ [s.input]

structure Peer where
  rcvNxt : UInt32
  window : UInt16
  peerMss : UInt16
  peerWnd : UInt16

def sendSeg (cfg : FilterConfig) (s : Socket) (seq ack : UInt32)
    (flags : UInt8) (window : UInt16) (body : Bytes) : ByteArray :=
  packet cfg ⟨s.seed.port,s.frames.length,seq.toNat,ack.toNat,flags,window⟩ body

def netConnect (s : Socket) (seed : Seed) : Socket :=
  { s with phase := .opening, seed, q := Queue.start (startSeq seed), input := [] }

def sendSyn (cfg : FilterConfig) (s : Socket) (window : UInt16) : Socket :=
  { s with phase := .sentSyn, frames := s.frames ++ [sendSeg cfg s s.seed.sequence 0 2 window []] }

def control (cfg : FilterConfig) (s : Socket) (rcv : UInt32) (window : UInt16)
    (fin : Bool) : Socket :=
  { s with phase := .online, frames := s.frames ++
    [sendSeg cfg s s.q.nxt rcv (if fin then 17 else 16) window []] }

def push (cfg : FilterConfig) (s : Socket) (p : Peer) : Socket :=
  { s with q := s.q.advance p.peerMss p.peerWnd, frames := s.frames ++
    [sendSeg cfg s s.q.nxt p.rcvNxt 24 p.window (s.q.bytes p.peerMss p.peerWnd)] }

def onAck (s : Socket) (ack : UInt32) : Socket := { s with q := s.q.ack ack }

inductive Poll where
  | accepted (ack : UInt32)
  | reply (rcv : UInt32) (window : UInt16)
  | timeout

def pollOnce (cfg : FilterConfig) (s : Socket) : Poll → Socket
  | .accepted ack => onAck s ack
  | .reply rcv window => control cfg s rcv window false
  | .timeout => { s with q := s.q.rewind }

def offer (s : Socket) (bytes : Bytes) : Socket :=
  { s with q := s.q.offer bytes, input := s.input ++ bytes }

def xportSend (s : Socket) (count : Nat) : Socket := { s with q := s.q.load count }

def xportRecv (cfg : FilterConfig) (s : Socket) (rcv : UInt32) (window : UInt16) : Socket :=
  control cfg s rcv window false

def netClose (s : Socket) : Socket :=
  { s with phase := .idle, prior := s.prior ++ [s.input] }

inductive Action where
  | connect (seed : Seed)
  | syn (window : UInt16)
  | handshake (rcv : UInt32) (window : UInt16)
  | callback (bytes : Bytes)
  | copy (count : Nat)
  | send (peer : Peer)
  | poll (event : Poll)
  | update (rcv : UInt32) (window : UInt16)
  | fin (rcv : UInt32) (window : UInt16)
  | close
  | silent

def step (cfg : FilterConfig) (s : Socket) : Action → Socket
  | .connect seed => netConnect s seed
  | .syn win => sendSyn cfg s win
  | .handshake rcv win => control cfg s rcv win false
  | .callback bytes => offer s bytes
  | .copy count => xportSend s count
  | .send p => push cfg s p
  | .poll e => pollOnce cfg s e
  | .update rcv win => xportRecv cfg s rcv win
  | .fin rcv win => control cfg s rcv win true
  | .close => netClose s
  | .silent => s

def Enabled (s : Socket) : Action → Prop
  | .connect _ => s.phase = .idle
  | .syn _ => s.phase = .opening ∨ s.phase = .sentSyn
  | .handshake _ _ => s.phase = .sentSyn
  | .send p => s.phase = .online ∧ 0 < s.q.count p.peerMss p.peerWnd
  | .silent => True
  | _ => s.phase = .online

inductive Reach (cfg : FilterConfig) : Socket → Prop where
  | initial : Reach cfg {}
  | next {s : Socket} (a : Action) : Reach cfg s → Enabled s a → Reach cfg (step cfg s a)

end Harness.Proofs.Headline.Transport
