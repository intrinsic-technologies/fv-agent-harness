import Harness.Proofs.ServiceSecureSendLoop
import Harness.Proofs.ServiceSecureSendStack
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

variable {xs : Bytes} {ok : Bool} {ra : Word}

theorem Sent.trace_gated (h : Sent env s t xs ok) :
    ∃ es used, Mixed env s t es ∧ SendTrace xs es used ok ∧
      (es ≠ [] → memLoad s.external verifiedAddr 8 = 1) := by
  by_cases yes : memLoad s.external verifiedAddr 8 = 1
  · obtain ⟨es,k,path,trace⟩ := h.path
    exact ⟨es,k,path,trace,fun _ => yes⟩
  have no : ok = false := Bool.eq_false_iff.mpr (mt h.gated yes)
  subst ok
  exact ⟨[],0,.walk (h.denied yes),.denied xs,fun bad => (bad rfl).elim⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
