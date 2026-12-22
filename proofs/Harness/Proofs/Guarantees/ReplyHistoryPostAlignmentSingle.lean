import Harness.Proofs.Guarantees.ReplyHistoryPostAlignmentSpec

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

theorem Tried.aligned {r : KernelRun} {k n i j : Nat} {h : History.State}
    {q : Bytes} {x : TlsExchange} (t : Tried r k i j h q x)
    (preserved : tlsAttempts r k j <+: tlsAttempts r k n) :
    (tlsAttempts r k n)[(tlsAttempts r k i).length]? = some x := by
  obtain ⟨tail,final⟩ := preserved
  rw [← final,t.attempts,List.append_assoc,List.singleton_append,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]

end Harness.Proofs.ReplyHistory
