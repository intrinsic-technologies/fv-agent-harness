import Harness.Proofs.ServiceHttpMachine
import Harness.Proofs.ServiceObservableHttp

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment)

theorem AllBlocksUsed.completeReply {xs : List Bytes}
    (used : AllBlocksUsed xs) (ok : Http.response xs ≠ []) :
    CompleteReply xs (Http.response xs) := by
  cases head : readHead ⟨[],xs,0⟩ with
  | none => simp [Http.response,head] at ok
  | some pair =>
    obtain ⟨mode,s⟩ := pair
    cases body : entity mode s with
    | none => simp [Http.response,head,body] at ok
    | some pair =>
      obtain ⟨raw,⟨pending,blocks,n⟩⟩ := pair
      have all := used _ _ _ _ head body
      change blocks = [] at all
      subst blocks
      by_cases empty : pending = []
      · subst pending
        refine ⟨mode,s,n,head,?_⟩
        simp only [Http.response,head,body,↓reduceIte]
      · simp [Http.response,head,body,empty] at ok

theorem AllBlocksUsed.sameResponse {xs ys : List Bytes}
    (used : AllBlocksUsed xs) (ok : Http.response xs ≠ [])
    (same : xs.flatten = ys.flatten) (valid : PositiveReads ys) :
    Http.response ys = Http.response xs :=
  (used.completeReply ok).reblock same valid

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s : X86.State σ} {env : Environment σ} [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
