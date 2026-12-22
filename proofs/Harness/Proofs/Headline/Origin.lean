import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Provider
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 4096
namespace Harness.Proofs.Headline

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition owner)

theorem noUnansweredCommands {r : KernelRun} {k n : Nat} {ed : Edition} {server : ProviderLog}
    (ordered : OrderedCommands r k n ed server (tlsExchanges r k n))
    (auth : ∀ turn body raw, (tlsExchanges r k n)[turn]? = some (body,raw) →
      server responses (label r k) turn body raw) :
    NoUnansweredCommands r k n server := by
  intro silent
  have empty : tlsExchanges r k n = [] := by
    cases h : tlsExchanges r k n with
    | nil => rfl
    | cons p ps =>
      exact (silent 0 p.1 p.2 (auth 0 _ _ (by rw [h]; rfl))).elim
  have sent := ordered.2.1
  rw [empty] at sent
  exact ⟨List.eq_nil_of_prefix_nil sent, List.eq_nil_of_prefix_nil (ordered.1.trans sent)⟩

theorem commands_zero (r : KernelRun) (k : Nat) (ed : Edition) (server : ProviderLog) :
    OrderedCommands r k 0 ed server (tlsExchanges r k 0) ∧
      NoUnansweredCommands r k 0 server := by
  refine ⟨⟨List.nil_prefix,List.nil_prefix,[],rfl,List.nodup_nil,?_⟩, fun _ => ⟨rfl,rfl⟩⟩
  intro i c pos
  simp at pos

end Harness.Proofs.Headline
