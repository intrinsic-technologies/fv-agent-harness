import Harness.Proofs.ServiceHttpLower

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte)

def asDigit (v : BitVec 32) : BitVec 32 :=
  let zero := (v.setWidth 64 + (-48#64)).setWidth 32
  let a := (v.setWidth 64 + (-97#64)).setWidth 32
  let hex := if !decide (a.toNat < 6) then 16 else v + (-87#32)
  if decide (zero.toNat < 10) then zero else hex

theorem digitExact : ∀ x : UInt8, (asDigit (sx (lower x))).toNat = digitValue x := by decide

theorem digitBound : ∀ x : UInt8, digitValue x ≤ 16 := by decide

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {x : UInt8} {ys : Bytes}

variable [DataModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
