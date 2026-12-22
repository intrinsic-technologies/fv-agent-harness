import Harness.Proofs.PipeByteOrigins
import Harness.Spec.Channel.HTTPS.Approval
import Harness.Spec.Agent.Service

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames)
open Disclosure hiding sent

theorem Service.length (s : Service) (k n : Nat) : (s.tape k n).length = k + n := by
  simp [tape]

theorem Service.next (s : Service) (k n : Nat) :
    s.tape k (n+1) = s.tape k n ++ [s.event n] := by
  simp [tape,List.range_succ,List.append_assoc]

variable {r : KernelRun} {k n i : Nat} {s : Service} {out : NicResult}

theorem Follows.cut (h : Follows r k n s) (le : i ≤ n) : Follows r k i s :=
  ⟨h.start,h.label,h.site,h.fixed,
   fun _ lt => h.event _ (Nat.lt_of_lt_of_le lt le),
   fun _ lt => h.output _ (Nat.lt_of_lt_of_le lt le)⟩

private theorem prelude (k : Nat) :
    (List.replicate k (Disclosure.Input.tick .idle)).filterMap asMessage = [] := by
  induction k with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.filterMap_cons]; exact ih

theorem Follows.consistent (h : Follows r k n s) :
    Consistent s.settings s.receipts (s.stage n) (taken r k n .request)
      (sent r k n .reply) (s.tape k n) := by
  induction n with
  | zero =>
    rw [h.start,beginAt]
    have log : (s.tape k 0).filterMap asMessage = [] := by
      simp only [Service.tape,List.range_zero,List.map_nil,List.append_nil,prelude]
    split <;> exact ⟨.start,List.prefix_rfl,List.nil_prefix,log⟩
  | succ n ih =>
    have prev := ih (h.cut (Nat.le_succ n))
    have move := h.event _ (Nat.lt_succ_self _)
    have step := prev.advance move
    rw [Service.next,Pipes.sent_next,Pipes.taken_next]
    exact ⟨step.valid,step.inputs.trans (List.prefix_append _ _),
      ((h.output _ (Nat.lt_succ_self _)).grow prev.outputs).trans move.output,step.log⟩

theorem Follows.release (h : Follows r k n s) :
    Release s.settings s.receipts (s.book n) (s.tape k n) :=
  h.consistent.release h.site h.fixed

theorem Follows.off (h : Follows r k n s) (e : Page.Entered r k out)
    (off : Page.offline r out) : s.stage n = disabled := by
  induction n with
  | zero => rw [h.start,beginAt,e.noLaunch off]; rfl
  | succ n ih =>
    have step := h.event _ (Nat.lt_succ_self _)
    rw [ih (h.cut (Nat.le_succ n)),disabled] at step
    exact step.endOnce.1

theorem Follows.unavailable (h : Follows r k n s) (e : Page.Entered r k out)
    (off : Page.offline r out) :
    (s.tape k n).filterMap asMessage = [] ∧ (s.tape k n).filterMap Disclosure.sent = [] ∧
      sent r k n .reply <+: failure.bytes := by
  have good := h.consistent
  rw [h.off e off] at good
  exact ⟨good.log,(good.io.2.exact good.valid).1,good.outputs⟩

end JobChannel.HTTPS.Agent
