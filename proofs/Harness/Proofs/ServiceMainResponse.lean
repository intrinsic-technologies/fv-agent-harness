import Harness.Proofs.ServiceMainSupply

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
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}

open History.Machine (Routine)
variable {wire raw : Bytes} {disc : Secure.Disclosure σ} {ra : Word}

structure Response (root s : X86.State σ) (key : Option Bytes) (loop : Main.Loop)
    (raw : Bytes) : Prop where
  ctx : Context root s key loop.history
  saved : Flight s key loop
  here : At s 0x4af5
  addr : gpr s 3 = rawPtr
  length : (dword s 0).toNat = raw.length
  bound : raw.length ≤ 0x400000
  data : Resident s.external rawPtr raw

end JobChannel.HTTPS.Agent.ServiceElf.Code
