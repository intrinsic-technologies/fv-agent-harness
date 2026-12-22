import Harness.Proofs.Controller.InboxAccount
import Harness.Proofs.Controller.Feed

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

namespace Inbox
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
open _root_.JobChannel.Harness.Traffic
variable {c c' c₀ : Harness.Traffic.Channel} {seen input rest : Bytes} {ring : Harness.Ring}
open _root_.JobChannel.Harness.Isolation
variable {f : Flow} {sent offered : Bytes} {fd : Nat}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
variable {slot : Nat} {extra : List Signal}

theorem consume (e : Intake origin pipe f x s d data rs z c c')
    (caller : CoreTransfer.Caller origin) (h : Path s t n) :
    Intake origin pipe f x t d data rs z c c' := by
  induction h with
  | nil => exact e
  | cons step _ ih =>
    have ok := internalSafe caller step
    cases e with
    | cpu _ _ st tail => exact ih (CoreTransfer.deterministic st step.step ▸ tail)
    | ret pc => exact (ok.2 pc).elim
    | wait atCall | park atCall _ | reply atCall _ _ _ => exact (ok.1 atCall).elim

theorem erase (run : Runs origin pipe x s d data rs out)
    (caller : CoreTransfer.Caller origin) (read : pipe.writes = false)
    (fits : Fits origin x (d.length+data.length))
    (e : Intake origin pipe f x s d data rs z c c') :
    Pull origin pipe f s rs z.state z.unused z.returned c c' := by
  induction run generalizing c with
  | user path _ ih => exact (ih fits (consume e caller path)).before caller path
  | complete exit _ | failed exit _ =>
    cases e with
    | ret pc => exact .ret pc
    | cpu _ before _ _ => exact (before exit.rip).elim
    | wait atCall | park atCall _ | reply atCall _ _ _ => exact (atReturn caller exit.rip atCall).elim
  | waiting call =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | wait atCall => exact .wait atCall
  | park call _ ih =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | park atCall tail => exact .park atCall (ih fits tail)
  | @reply s d data rs out v n call amount _ ih =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | reply atCall kernel event tail =>
      refine .reply atCall (readBack call read fits kernel) event ?_
      have span : (d ++ data.take n).length + (data.drop n).length = d.length + data.length := by
        rw [List.length_append,Nat.add_assoc,← List.length_append,List.take_append_drop]
      rw [call.trap.copied,← amount] at kernel tail
      exact ih _ kernel.reply (by rw [span]; exact fits) tail

open _root_.JobChannel.Harness.Traffic.Atomic

theorem supply (lane : Lane pipe f slot) (run : Runs origin pipe x s d data rs out)
    (caller : CoreTransfer.Caller origin) (fits : Fits origin x (d.length+data.length))
    (e : Session origin pipe x s d data rs z) (vac : Vacant ring) (rest seen : Bytes) :
    ∃ r, Vacant r ∧ Pull origin pipe f s rs z.state z.unused z.returned
      (state ring (data ++ rest) (seen ++ d)) (state r (z.pending ++ rest) (seen ++ z.sent)) := by
  obtain ⟨r,h,feed⟩ := feedPipe lane run caller e vac rest seen
  exact ⟨r,h,erase run caller (by cases lane <;> rfl) fits feed⟩

end Inbox

end JobChannel.Controller
