import Harness.Proofs.SpecSupport.Network.TCP.Queue

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

inductive Control where
  | syn | ack | fin
  deriving DecidableEq, Repr

inductive Move where
  | load (cap : Nat)
  | acknowledge (toSeq : UInt32)
  | timeout
  | push (mss wnd : UInt16) (rcv : UInt32) (window : UInt16)
  | control (kind : Control) (rcv : UInt32) (window : UInt16)
  deriving DecidableEq, Repr

def startSeq (s : Seed) := s.sequence + 1

structure Sender where
  q : Queue
  sent : Array ByteArray

variable {cfg : FilterConfig} {s : Seed} {input : Bytes} {z : Sender} {f : ByteArray}

end JobChannel.Network.TCP
