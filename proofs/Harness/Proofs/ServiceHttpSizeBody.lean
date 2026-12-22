import Harness.Proofs.ServiceHttpNumber
import Harness.Proofs.ServiceHttpLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte byteEq)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {xs : Bytes}
    {n r i j : Nat} {ans : Option Nat} {p : Word} {vs : List Word}

variable [StackModel σ]

def WroteSize (s t : X86.State σ) (p : Word) : Option Nat → Prop
  | none => t.external = s.external
  | some n => t.external = memStore s.external p (BitVec.ofNat 32 n) ∧
      (memLoad t.external p 32).toNat = n ∧ n ≤ bodyMax

def passedSize (ans : Option Nat) : BitVec 32 := if ans.isSome then 1 else 0

variable [Separate σ]

omit [StackModel σ] in
theorem WroteSize.change (h : WroteSize s t p ans) (w : DataWritable s p 4) :
    Binary.Change s t p.toNat (p.toNat+4) := by
  cases ans with
  | none => exact .still h
  | some _ => exact Binary.store h.1 (Nat.le_trans w.low MemoryLayout.limit_le)

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
