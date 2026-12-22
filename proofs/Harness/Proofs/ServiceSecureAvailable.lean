import Harness.Proofs.ServiceSecureNow
import Harness.Proofs.Broker.Context
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable {value : Clock.Reading} {ra : Word}

def inTime (now deadline finishBy : Word) : Bool :=
  now != 0 && now.toNat < deadline.toNat && now.toNat < finishBy.toNat

omit [Bindings] in
theorem timeBits (a b c : Bool) :
    (((if c then 1 else 0 : BitVec 8) &&& (if b then 1 else 0) &&&
      (if a then 1 else 0)).setWidth 64) = if a && b && c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Secure
