import Harness.Proofs.Broker.InitCode
import Harness.Proofs.Broker.Fill

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

inductive Part where
  | nonce | label | binding | key | suffix
  deriving DecidableEq

namespace Part

def code : Part → Region
  | .key | .suffix => initCode
  | _ => transformCode

def first : Part → Nat
  | .nonce => 0x26a
  | .label => 0x27d
  | .binding => 0x297
  | .key => 0xeb0
  | .suffix => 0xed0

def putAt : Part → Nat
  | .nonce => 0x26e
  | .label => 0x281
  | .binding => 0x29b
  | .key => 0xeb5
  | .suffix => 0xed5

def incAt : Part → Nat
  | .nonce => 0x272
  | .label => 0x285
  | .binding => 0x29f
  | .key => 0xeb8
  | .suffix => 0xed9

def doneAt : Part → Nat
  | .nonce => 0x27b
  | .label => 0x28e
  | .binding => 0x2a8
  | .key => 0xec1
  | .suffix => 0xede

def tmp : Part → Reg
  | .nonce => 1
  | .label => 1
  | .binding => 2
  | .key => 1
  | .suffix => 1

def src : Part → Reg
  | .nonce => 14
  | .label => 14
  | .binding => 1
  | .key => 6
  | .suffix => 2

def extra : Part → Word
  | .nonce => 0
  | .label => 0
  | .binding => 32
  | .key => -8
  | .suffix => 12

def dst : Part → Reg
  | .nonce => 4
  | .label => 4
  | .binding => 4
  | .key => 7
  | .suffix => 7

def offset : Part → Word
  | .nonce => 16
  | .label => 32
  | .binding => 42
  | .key => 0
  | .suffix => 48

def initial : Part → Word
  | .nonce => 0
  | .label => 0
  | .binding => 0
  | .key => 8
  | .suffix => -8

def count : Part → Nat
  | .nonce => 6
  | .label => 10
  | .binding => 32
  | .key => 32
  | .suffix => 8

def source (l : Part) (s : X86.State σ) := gpr s l.src + (l.initial + l.extra)
def target (l : Part) (s : X86.State σ) := gpr s l.dst + (l.initial + l.offset)
def cursor (l : Part) (i : Nat) := bump l.initial i
def pc (l : Part) (i : Nat) := if i < l.count then l.first else l.doneAt

def fromAddr (l : Part) (s : X86.State σ) :=
  match l with
  | .nonce | .label | .binding => gpr s 0 + (gpr s l.src <<< 0) + l.extra
  | .key | .suffix => gpr s l.src + (gpr s 0 <<< 0) + l.extra

def toAddr (l : Part) (s : X86.State σ) :=
  gpr s l.dst + (gpr s 0 <<< 0) + l.offset

end Part

end Binary

end JobChannel.Broker.Linked
