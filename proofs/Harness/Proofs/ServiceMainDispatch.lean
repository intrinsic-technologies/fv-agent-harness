import Harness.Proofs.ServiceMainInput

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

omit [Bindings] in
theorem validSize (ok : Main.parseHeader xs = some n) : 0 < n ∧ n ≤ 0x200000 := by
  unfold Main.parseHeader at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i good
      have eq := Option.some.inj ok
      omega
    · contradiction
  · contradiction

def Parsed (root t : X86.State σ) (key : Option Bytes) (loop : Main.Loop) : Option Nat → Prop
  | none => Context root t key loop.history ∧ At t 0x4bfd
  | some n => Body root t key loop n ∧ Prefix .requestData t []

end JobChannel.HTTPS.Agent.ServiceElf.Code
