import Harness.Proofs.Controller.AfterWrite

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}

structure WriteResult (img : ByteArray) (s : X86.State σ) (vs : List Word)
    (a : X86.State σ) (x : Word) (before after : Bytes)
    (z : Stop σ) (out : Harness.Transfer) : Prop where
  sent : before ++ z.sent = out.sent
  pending : z.pending ++ after = out.pending
  rest : z.unused.map Signal.outcome = out.rest
  endState : match out.status with
    | .waiting => z.returned = false ∧ Request a .request x z.state z.sent z.pending
    | .failed => z.returned = true ∧ ∃ t, Compiled.Cursor sendCode z.state t 0x1b9 ∧ Advanced img s t 0x1b9 vs
    | .complete => z.returned = true ∧ ∃ t, Compiled.Cursor sendCode z.state t 0x12c ∧ Advanced img s t 0x12c vs

theorem WriteResult.bytes (f : Harness.Frame) (outcomes : List Harness.Outcome)
    (h : WriteResult img s vs a x d raw z (Harness.send f outcomes)) :
    (d ++ z.sent) ++ (z.pending ++ raw) = f.bytes ∧
    ((Harness.send f outcomes).status = .complete → d ++ z.sent = f.bytes) := by
  rw [h.sent,h.pending]
  exact Harness.send_partition _ _

theorem sendAfterHeader (data : Bytes) (rs : List Signal)
    (h : Agrees a .request headerAddr []
      (Harness.transfer (Harness.Frame.request data).header (rs.map Signal.outcome)) z)
    (ok : (Harness.transfer (Harness.Frame.request data).header
      (rs.map Signal.outcome)).status = .complete) :
    Harness.send (Harness.Frame.request data) (rs.map Signal.outcome) =
      { Harness.transfer data (z.unused.map Signal.outcome) with
        sent := z.sent ++ (Harness.transfer data (z.unused.map Signal.outcome)).sent } := by
  rw [h.unused,h.sent,List.nil_append]
  simp only [Harness.send,ok,↓reduceIte]
  rfl

end JobChannel.Controller
