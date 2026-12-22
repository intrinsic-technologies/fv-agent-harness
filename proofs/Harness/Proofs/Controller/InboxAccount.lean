import Harness.Proofs.Controller.ReadAhead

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

theorem account (run : Runs origin pipe x s d data rs out)
    (caller : CoreTransfer.Caller origin) (read : pipe.writes = false)
    (fits : Fits origin x (d.length+data.length))
    (e : Pull origin pipe f s rs w unused back c c') (ok : Valid input c)
    (pos : c.received = seen ++ d) (ahead : ReadAhead input (seen ++ d) data) :
    ∃ sent pending, Intake origin pipe f x s d data rs ⟨w,sent,pending,unused,back⟩ c c' := by
  induction run generalizing c with
  | user path _ ih =>
    obtain ⟨sent,rest,session⟩ := ih fits (e.consume caller path) ok pos ahead
    exact ⟨sent,rest,session.before path caller⟩
  | complete exit _ | failed exit _ =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e.returned caller exit.rip
    exact ⟨_,_,.ret exit.rip⟩
  | waiting call =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | wait atCall => exact ⟨_,_,.wait atCall⟩
  | park call _ ih =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | park atCall tail =>
      obtain ⟨sent,rest,session⟩ := ih fits tail ok pos ahead
      exact ⟨sent,rest,.park atCall session⟩
  | @reply s d data rs out v n call amount _ ih =>
    cases e with
    | cpu no _ _ _ => exact (no call.trap.pc_is_call).elim
    | ret pc => exact (atReturn caller pc call.trap.pc_is_call).elim
    | @reply _ t _ _ _ _ _ c₀ _ _ atCall raw kernel event tail =>
      obtain ⟨next,eq⟩ := event.next ok
      have len := (call.trap.copied v).trans amount.symm
      have size := kernel.count.trans len
      have bound : raw.length ≤ data.length := by rw [size,amount]; exact delta_bound ..
      have buf := ahead.actual (by rw [← pos,← eq]; exact isPrefix next) bound
      rw [size] at buf
      subst raw
      have copy := kernel.copy call read fits
      rw [pos,List.append_assoc] at eq
      have span : (d ++ data.take n).length + (data.drop n).length = d.length + data.length := by
        rw [List.length_append,Nat.add_assoc,← List.length_append,List.take_append_drop]
      obtain ⟨sent,rest,session⟩ := ih _ copy.reply (by rw [span]; exact fits)
        tail next eq (ahead.drop n)
      rw [← len] at copy session event
      exact ⟨sent,rest,.reply atCall copy event session⟩

end Inbox

end JobChannel.Controller
