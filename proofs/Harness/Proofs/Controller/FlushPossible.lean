import Harness.Proofs.Controller.WritePossible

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
variable {slot : Nat} {extra : List Signal}

open _root_.JobChannel.Harness.Traffic.Atomic

def blocksFor (data : Bytes) := (splitRecord data).map fun b => Signal.reply (word b.length)

omit [Bindings] in
theorem nextBlock (live : data ≠ []) :
    blocksFor data = .reply (word (Harness.count data)) ::
      blocksFor (data.drop (Harness.count data)) := by
  rw [blocksFor,splitRecord,dite_eq_right live,List.map_cons,List.length_take,
    Nat.min_eq_left (Harness.count_bounds live).2.2]; rfl

theorem possible (lane : Lane pipe f slot) (run : Runs origin pipe x s d data rs out)
    (caller : CoreTransfer.Caller origin) (e : Session origin pipe x s d data rs z)
    (start : Drainable f c (seen ++ d)) (size : rs = blocksFor data ++ extra) :
    ∃ c', Flush origin pipe f s rs z.state z.unused z.returned c c' ∧
      Drainable f c' (seen ++ z.sent) := by
  induction run generalizing c with
  | user path _ ih =>
    obtain ⟨q,ok,ready⟩ := ih (path.consume caller e) start size
    exact ⟨q,ok.before caller path,ready⟩
  | complete exit _ | failed exit _ =>
    rw [e.exit caller exit.rip]
    exact ⟨_,.ret exit.rip,start⟩
  | waiting call =>
    rw [e.idle caller call.trap.pc_is_call]
    exact ⟨_,.wait call.trap.pc_is_call,start⟩
  | park call _ _ =>
    rw [nextBlock call.trap.live,List.cons_append] at size
    cases (List.cons.inj size).1
  | @reply s d data rs out v n call amount _ ih =>
    rw [nextBlock call.trap.live,List.cons_append] at size
    obtain ⟨same,more⟩ := List.cons.inj size
    injection same with val
    subst v
    obtain ⟨t,kernel,tail⟩ := e.resumed caller call.trap
    obtain ⟨next,event,drain⟩ := Event.possible lane start call
    rw [← amount] at kernel tail
    have len := amount.trans (fullCount call.trap.live)
    rw [← len,List.append_assoc] at drain
    rw [← len] at more
    obtain ⟨q,ok,ready⟩ := ih _ kernel.reply tail drain more
    exact ⟨_,.reply call.trap.pc_is_call (WriteBack.ofCopy kernel lane.writes) event ok,ready⟩

end Outbox

end JobChannel.Controller
