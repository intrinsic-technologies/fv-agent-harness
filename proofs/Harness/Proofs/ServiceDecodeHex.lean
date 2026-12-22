import Harness.Proofs.ToolsStringPath
import Harness.Proofs.Service.ElfBytes

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools
open ToolsArgs (digitValue hex4 hexLoop HexResult packDigit leChecks widenByte hex4_eq hex4_short)

def hexCode : Region := ⟨0x4386, [
    0x48,0x8b,0x4f,0x08,0x48,0x8b,0x57,0x10,0x48,0x29,0xca,0x31,0xc0,0x48,0x83,0xfa,
    0x04,0x7c,0x61,0x55,0x48,0x89,0xe5,0x48,0xff,0xc1,0x31,0xc0,0xba,0x04,0x00,0x00,
    0x00,0x48,0x89,0x4f,0x08,0x44,0x0f,0xb6,0x41,0xff,0xc1,0xe0,0x04,0x45,0x8d,0x48,
    0xd0,0x41,0x80,0xf9,0x09,0x77,0x08,0x44,0x01,0xc0,0x83,0xc0,0xd0,0xeb,0x22,0x45,
    0x8d,0x48,0x9f,0x41,0x80,0xf9,0x05,0x77,0x08,0x44,0x01,0xc0,0x83,0xc0,0xa9,0xeb,
    0x10,0x45,0x8d,0x48,0xbf,0x41,0x80,0xf9,0x05,0x77,0x16,0x44,0x01,0xc0,0x83,0xc0,
    0xc9,0x48,0xff,0xc1,0xff,0xca,0x75,0xb9,0x89,0x06,0xb8,0x01,0x00,0x00,0x00,0xeb,
    0x02,0x31,0xc0,0x5d,0xc3]⟩

theorem hexFound : hexCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

variable [DataModel σ] [StackModel σ]

def startPtr (s : X86.State σ) := memLoad s.external (gpr s 7 + 8) 64
def inputPtr (s : X86.State σ) (k : Nat) := startPtr s + BitVec.ofNat 64 k

def afterDigits (s : X86.State σ) : Nat → σ
  | 0 => memStore s.external (pushAddr s) (gpr s 5)
  | k+1 => memStore (afterDigits s k) (gpr s 7 + 8) (inputPtr s (k+1))

def hexStores (s : X86.State σ) (k : Nat) (out : Option Nat) : σ :=
  match out with
  | none => afterDigits s k
  | some v => memStore (afterDigits s k) (gpr s 6) (BitVec.ofNat 32 v)

structure HexLayout (s : X86.State σ) (raw : Bytes) : Prop where
  first : DataReadable s (gpr s 7 + 8) 8
  last : DataReadable s (gpr s 7 + 16) 8
  size : (memLoad s.external (gpr s 7 + 16) 64 - startPtr s).toNat = raw.length
  bound : raw.length < 2^63
  returnReadable : DataReadable s (stackPtr s) 8
  spill : DataWritable s (pushAddr s) 8
  code : ∀ k, k ≤ 4 → ∀ t : X86.State σ, t.external = afterDigits s k → CodeIn hexCode.code t
  cursor : ∀ k, k < 4 → ∀ t : X86.State σ, t.external = afterDigits s k → DataWritable t (gpr s 7 + 8) 8
  input : ∀ k, k < 4 → ∀ b, raw[k]? = some b → ∀ t : X86.State σ, t.external = afterDigits s (k+1) →
    DataReadable t (inputPtr s k) 1 ∧ memLoad t.external (inputPtr s k) 8 = b.toBitVec
  output : ∀ t : X86.State σ, t.external = afterDigits s 4 → DataWritable t (gpr s 6) 4
  restore : ∀ k, k ≤ 4 → ∀ result : Option Nat, ∀ t : X86.State σ,
    t.external = hexStores s k result →
    CodeIn hexCode.code t ∧ DataReadable t (pushAddr s) 8 ∧ DataReadable t (stackPtr s) 8 ∧
    memLoad t.external (pushAddr s) 64 = gpr s 5 ∧ memLoad t.external (stackPtr s) 64 = stackTop s
  target : (stackTop s).toNat < memoryLimit σ

def finalHexMemory (s : X86.State σ) (raw : Bytes) : σ :=
  if raw.length < 4 then s.external
  else hexStores s (raw.length - (hex4 raw).rest.length) (hex4 raw).written

structure HexReturn (s t : X86.State σ) (raw : Bytes) : Prop where
  path : LocalPath hexCode s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  mem : t.external = finalHexMemory s raw
  result : dword t 0 = if (codeUnit raw).isSome then 1 else 0

end JobChannel.HTTPS.Agent.ServiceElf.Decode
