import Harness.Proofs.ServiceHttpDigit
import Harness.Proofs.ServiceHttpLower
import Harness.Proofs.ServiceHttpSetup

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
    {s t u : X86.State σ} {x : UInt8} {xs : Bytes} {n r i j : Nat} {ans : Option Nat}

variable [DataModel σ]

structure DigitInput (s : X86.State σ) (x : UInt8) (xs : Bytes) (r n : Nat) : Prop where
  pc : At s 0x22dd
  pos : 0 < r
  ecx : dword s 1 = 16
  radix : (dword s 14).toNat = r
  num : (dword s 7).toNat = n
  fail : dword s 12 = 0
  byte : octet s 0 = x.toBitVec
  src : CStringAt s (gpr s 15) xs

variable [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
