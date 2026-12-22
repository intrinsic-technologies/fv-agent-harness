import Harness.Proofs.ServiceHttpParseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd Point Mixed Environment dataStart)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra : Word} {env : Environment σ}
    {i j n k lo hi : Nat} {xs ys raw : Bytes} {bs ds : List Bytes} {ans : Option Bytes}

variable {pos : Nat} {written part : Bytes}

structure Reached (env : Environment σ) (s t : X86.State σ) (j : Nat) (bs : List Bytes)
    (pos : Nat := 0) (written : Bytes := []) : Prop where
  path : ∃ es, Mixed env s t es ∧ Reads es bs
  here : FrameAt t j
  sp : stackPtr t = stackPtr s
  delta : ResponseDelta s t ((stackPtr s).toNat+56)
  writes : RawWrites s t pos written

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
