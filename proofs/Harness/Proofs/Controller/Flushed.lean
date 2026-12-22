import Harness.Proofs.Controller.Flush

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

namespace Outbox
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
open _root_.JobChannel.Harness.Traffic
variable {c c' c₀ : Harness.Traffic.Channel} {seen input rest : Bytes} {ring : Harness.Ring}
open _root_.JobChannel.Harness.Isolation
variable {f : Flow} {sent offered : Bytes} {fd : Nat}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}

theorem beforeCopy (e : Session origin pipe x t d data rs z)
    (caller : CoreTransfer.Caller origin) (h : Path s t n) :
    Session origin pipe x s d data rs z := by
  induction h with
  | nil => exact e
  | cons cpu _ ih =>
    obtain ⟨user,before⟩ := internalSafe caller cpu
    exact .cpu user before cpu.step (ih e)

theorem account (run : Runs origin pipe x s d data rs out)
    (caller : CoreTransfer.Caller origin) (writes : pipe.writes = true)
    (e : Flush origin pipe f s rs w unused back c c') (ok : Outbox.Ready (seen ++ d) c) :
    ∃ sent pending, Session origin pipe x s d data rs ⟨w,sent,pending,unused,back⟩ ∧
      Outbox.Ready (seen ++ sent) c' := by
  induction run generalizing c with
  | user path _ ih =>
    obtain ⟨sent,rest,session,done_⟩ := ih (e.consume caller path) ok
    exact ⟨sent,rest,beforeCopy session caller path,done_⟩
  | complete exit _ | failed exit _ =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e.returned caller exit.rip
    exact ⟨_,_,.ret exit.rip,ok⟩
  | waiting call =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | wait atCall => exact ⟨_,_,.wait atCall,ok⟩
  | park call _ ih =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | park atCall tail =>
      obtain ⟨sent,rest,session,done_⟩ := ih tail ok
      exact ⟨sent,rest,.park atCall session,done_⟩
  | @reply s d data rs out v n call amount _ ih =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | reply atCall kernel event tail =>
      have step := event.next ok call writes
      have copy := kernel.copy (raw := data.take (copied s v)) call writes
      have len := (call.trap.copied v).trans amount.symm
      rw [List.append_assoc,len] at step
      rw [len] at copy
      obtain ⟨sent,rest,session,done_⟩ := ih _ copy.reply tail step
      rw [← len] at copy session
      exact ⟨sent,rest,.reply atCall copy session,done_⟩

end Outbox

end JobChannel.Controller
