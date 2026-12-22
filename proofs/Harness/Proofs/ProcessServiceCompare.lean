import Harness.Proofs.Guarantees.ReplyHistoryPostAlignmentPair
import Harness.Proofs.ProcessServiceCompareMeasured

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessServiceCompare

open Harness.Spec.Headline
open Harness.Proofs.ReplyHistory
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

variable {r s : KernelRun} {k n j m turn : Nat}
    {prior lreq rreq left right : Bytes} {h g : History.State}
    {xs ys : List (List Bytes)}

private theorem fullTag (body out : Bytes) :
    [0x11] <+: (Frame.reply body).bytes ++ out :=
  ⟨(JobChannel.le32 body.length ++ body) ++ out, rfl⟩

theorem compareLocated (pair : Align.Pair historyCheck)
    (first : Located historyCheck r k n turn prior h lreq xs left)
    (second : Located historyCheck s j m turn prior g rreq ys right)
    (aligned : Aligned h g) (shared : Shared r k n s j m turn prior left right)
    (same : xs.map List.flatten = ys.map List.flatten) :
    RepliesAgree r k n s j m := by
  induction first generalizing g rreq ys right with
  | pending => exact shared.compatible (.inl List.nil_prefix)
  | unavailable sent =>
    cases second with
    | pending => exact shared.compatible (.inr List.nil_prefix)
    | unavailable sent' => exact shared.parts sent sent'
    | error | writing | complete => simp at same
  | error posted valid cause sent =>
    cases second with
    | pending => exact shared.compatible (.inr List.nil_prefix)
    | unavailable => simp at same
    | error _ _ _ sent' => exact shared.parts sent sent'
    | writing reply test sent' =>
      exact agreementFlip (compareError pair shared.flip aligned.symm (List.cons.inj same).1.symm
        reply test posted valid cause sent (replyTag sent'))
    | complete reply test _ =>
      exact agreementFlip (compareError pair shared.flip aligned.symm (List.cons.inj same).1.symm
        reply test posted valid cause sent (fun _ => fullTag _ _))
  | writing reply test sent =>
    cases second with
    | pending => exact shared.compatible (.inr List.nil_prefix)
    | unavailable => simp at same
    | error posted valid cause sent' =>
      exact compareError pair shared aligned (List.cons.inj same).1
        reply test posted valid cause sent' (replyTag sent)
    | writing reply' _ sent' =>
      obtain ⟨eq, _⟩ := acceptedPair aligned (List.cons.inj same).1 reply reply'
      rw [eq] at sent
      exact shared.parts sent sent'
    | complete reply' _ _ =>
      obtain ⟨eq, _⟩ := acceptedPair aligned (List.cons.inj same).1 reply reply'
      rw [eq] at sent
      exact shared.compatible (.inl (sent.trans (List.prefix_append _ _)))
  | complete reply test _ ih =>
    cases second with
    | pending => exact shared.compatible (.inr List.nil_prefix)
    | unavailable => simp at same
    | error posted valid cause sent' =>
      exact compareError pair shared aligned (List.cons.inj same).1
        reply test posted valid cause sent' (fun _ => fullTag _ _)
    | writing reply' _ sent' =>
      obtain ⟨eq, _⟩ := acceptedPair aligned (List.cons.inj same).1 reply reply'
      rw [← eq] at sent'
      exact shared.compatible (.inr (sent'.trans (List.prefix_append _ _)))
    | complete reply' _ later =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      obtain ⟨rfl, next⟩ := acceptedPair aligned head reply reply'
      exact ih later next (shared.step reply.frame) tail

theorem compareAt (pair : Align.Pair historyCheck)
    (first : LocatedAt historyCheck r k n) (second : LocatedAt historyCheck s j m)
    (same : SameProviderReplies r k n s j m) :
    RepliesAgree r k n s j m := by
  apply compareLocated pair first second ⟨rfl, rfl⟩ Shared.start
  simpa only [ServiceObservable.readGroups, SameProviderReplies, tlsIn,
    List.map_map, Function.comp_def] using same

theorem repliesAtCuts (pair : Align.Pair historyCheck) (histories : LocatedHistories historyCheck) :
    RepliesAtCuts := by
  intro r s ed pin pin' _ t u covered covered' tls tls'
  dsimp only
  intro _ same
  exact compareAt pair (histories r ed pin t covered tls) (histories s ed pin' u covered' tls') same

theorem ofHistories : LocatedHistories historyCheck → RepliesAtCuts :=
  repliesAtCuts Align.pair

end Harness.Proofs.ProcessServiceCompare
