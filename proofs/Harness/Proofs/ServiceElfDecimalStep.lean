import Harness.Proofs.ServiceElfDecimal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Decimal
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep textEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

variable [DataModel σ]

def scratch : List Reg := [0,1,2,6,8,11]

variable [Separate σ]

omit [Bindings] in
theorem width (n : Nat) (small : n ≤ 4194304) :
    0 < (Http.decimal n).length ∧ (Http.decimal n).length ≤ 7 := by
  refine ⟨?_,Http.decimal_length (by decide) (by omega)⟩
  rw [Http.decimal]
  split <;> simp

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] [Separate σ] in
theorem singleton {m : σ} {x : Word} {b : UInt8} (r : PhysicalMemory.read m x = some b) :
    Resident m x [b] := by
  intro i lt
  have eq : i = 0 := by simp at lt; exact lt
  subst i
  rw [bump_zero]
  exact r

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Decimal
