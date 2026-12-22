import Kernel.Spec.Machine.Model
import Kernel.Spec.Machine.Virtual
import Harness.Spec.Channel.Harness.Tools

set_option autoImplicit false

namespace Harness.Spec.ToolsArgs

open X86 X86.Machine X86.Helpers X86.UserProcess
open Kernel.Spec.Machine
open JobChannel (Bytes)
open JobChannel.Harness (Frame Tool argsMax text literal)
open JobChannel.Harness.Tools (Action ValidAction prepare Path)

abbrev Word := BitVec 64

def bump (a : Word) (n : Nat) : Word := a + BitVec.ofNat 64 n

/-- Code bytes at RX offset `base` of the executable segment. -/
structure Region where
  base : Nat
  bytes : Bytes

def memcpyCode : Region := ⟨0xef0, [
    0x55,0x48,0x89,0xe5,0x48,0x89,0xf8,0x48,0x85,0xd2,0x74,0x14,0x31,0xc9,0x66,0x90,
    0x0f,0xb6,0x3c,0x0e,0x40,0x88,0x3c,0x08,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xf0,
    0x5d,0xc3]⟩

def digitValue (b : UInt8) : Option Nat :=
  if b - 48 ≤ 9 then some (b.toNat - 48)
  else if b - 97 ≤ 5 then some (b.toNat - 87)
  else if b - 65 ≤ 5 then some (b.toNat - 55)
  else none

structure HexResult where
  rest : Bytes
  written : Option Nat
  deriving DecidableEq

structure Buffers where
  first : Bytes
  second : Bytes
  value : Bytes
  deriving DecidableEq, Repr

def outputs (a : Action) : Buffers :=
  ⟨a.first.bytes ++ [0], (a.second.map Path.bytes).getD [] ++ [0], a.value ++ [0]⟩

section MachineSpec

variable {σ : Type} [PhysicalMemory σ]

def Resident (m : σ) (a : Word) (b : Bytes) : Prop :=
  ∀ i (h : i < b.length), PhysicalMemory.read m (bump a i) = some b[i]

def slotSP (s : X86.State σ) : Nat → Word
  | 0 => stackPtr s
  | k + 1 => slotSP s k - 8

variable [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]

variable [MemoryModel σ]

variable [DataModel σ]

structure ByteSource (s : X86.State σ) (x : Word) (raw : Bytes) : Prop where
  read : ∀ i, i < raw.length → DataReadable s (bump x i) 1
  data : Resident s.external x raw

structure CStringAt (t : X86.State σ) (a : Word) (xs : Bytes) : Prop where
  src : ByteSource t a (xs ++ [0])
  clean : 0 ∉ xs

end MachineSpec

end Harness.Spec.ToolsArgs
