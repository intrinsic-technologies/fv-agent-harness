import Harness.Proofs.Controller.WriteResult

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
variable [Separate σ] {ed : Edition} {m : Stop σ}

theorem stopHeader (file : sendCode.found img)
    (room : headerEnd + 16 ≤ (stackPtr s).toNat)
    (h : Dispatch img s t a 0xee 0xf3 vs .request headerAddr (Harness.Frame.request data).header)
    (e : Session a .request headerAddr a [] (Harness.Frame.request data).header rs z)
    (short : (Harness.transfer (Harness.Frame.request data).header
      (rs.map Signal.outcome)).status ≠ .complete) :
    WriteResult img s vs a headerAddr [] data z
      (Harness.send (Harness.Frame.request data) (rs.map Signal.outcome)) := by
  simp only [Harness.send,ite_eq_right short]
  have agree := h.invocation.admits e
  refine ⟨by rw [agree.sent,List.nil_append,List.nil_append],by rw [agree.pending]; rfl,agree.unused,?_⟩
  have fin := agree.endState
  dsimp only
  cases result : (Harness.transfer (Harness.Frame.request data).header (rs.map Signal.outcome)).status
  · exact (short result).elim
  · rw [result] at fin
    have back := h.returned e fin.2 room
    obtain ⟨w,tail,pw,kept,io⟩ := headerFailure file back.point back.result
    exact ⟨fin.1,w,tail,advanceHeader back pw tail kept io⟩
  · rw [result] at fin
    exact fin

end JobChannel.Controller
