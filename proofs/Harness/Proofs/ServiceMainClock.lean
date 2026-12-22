import Harness.Proofs.ServiceMainBoot
import Harness.Proofs.ServiceSecureClockSource

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Secure
open Launch.Machine (srcEnd dstAddr srcAddr keyAddr textEnd)
variable [DataModel σ] [StackModel σ] [Separate σ]
    {root a : X86.State σ} {p : ByteArray} {value : Clock.Reading} {env : Environment σ}

structure ClockTick (env : Environment σ) (s t : X86.State σ) (ret : Nat)
    (value : Clock.Reading) : Prop where
  path : ∃ a b, Mixed env s t [.syscall a b] ∧ At a 0x279 ∧ Clock.Response a b value
  here : At t ret
  answer : gpr t 0 = value.ns
  sp : stackPtr t = stackPtr s
  delta : Binary.Change s t ((stackPtr s).toNat-48) (stackPtr s).toNat

variable {accepts : Clock.Reading → Prop}

def failed (p file : ByteArray) (value : Clock.Reading) : Bool :=
  !(Page.parse p file).isSome || (value.ns == 0)

structure FirstRead (env : Environment σ) (root s t : X86.State σ)
    (p file : ByteArray) (value : Clock.Reading) : Prop where
  path : ∃ a b, Mixed env s t [.syscall a b] ∧ At a 0x279 ∧ Clock.Response a b value
  frame : Base root t
  top : At t Port.requestHead.top
  index : Port.requestHead.used t = 0
  budget : gpr t 12 = 0x2000000
  turn : gpr t 10 = 0
  cap : gpr t 14 = 0x1000
  query : gpr t 15 = 0x100de7db0
  began : gpr t 9 = value.ns
  blocked : low t 13 = flagByte (failed p file value)
  delta : Binary.Change s t ((stackPtr s).toNat-48) (stackPtr s).toNat

end JobChannel.HTTPS.Agent.ServiceElf.Code
