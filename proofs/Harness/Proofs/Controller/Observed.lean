import Harness.Proofs.Controller.PlanBound

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Dispatch
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Traffic

variable {q : Ports} {raw results read : Bytes} {cfg : Harness.Config} {pipe : Harness.Pipe}

section
omit [Bindings]

def observe (p : Isolation.Flow) (c : Traffic.Channel) (attempts : List Attempt) :=
  (attempts.foldl (Traffic.act p) c).received

structure VisibleOutputs (cfg : Harness.Config) (raw results : Bytes) (q : Ports) : Prop where
  authorized : Authorized cfg requestAllowance [] raw results (agent cfg raw results).writes
  requests : ∀ re, observe .request q.request re <+:
    planned .request (agent cfg raw results).writes
  commands : ∀ ce, observe .command q.command ce <+:
    planned .command (agent cfg raw results).writes
  complete : ∀ re ce k,
    drain .request k (observe .request q.request re) <+:
      expected .request (agent cfg raw results).writes ∧
    drain .command k (observe .command q.command ce) <+:
      expected .command (agent cfg raw results).writes

theorem completeOfPrefix (readable : read <+: planned pipe (agent cfg raw results).writes)
    (k : Nat) : drain pipe k read <+: expected pipe (agent cfg raw results).writes := by
  apply drain_prefix _ _ _ _ _ readable
  intro frame h
  obtain ⟨o,hm,fromOutput⟩ := List.mem_filterMap.mp h
  split at fromOutput
  · rename_i he
    cases fromOutput
    rw [← he]
    exact (core_guarantees cfg raw results).2.2 _ hm
  · contradiction

end
end Dispatch
end JobChannel.Controller
