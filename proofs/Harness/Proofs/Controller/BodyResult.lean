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

theorem finishBody (file : sendCode.found img)
    (room : headerEnd + 16 ≤ (stackPtr s).toNat)
    (header : Agrees origin .request headerAddr []
      (Harness.transfer (Harness.Frame.request data).header (rs.map Signal.outcome)) m)
    (ok : (Harness.transfer (Harness.Frame.request data).header
      (rs.map Signal.outcome)).status = .complete)
    (first : Advanced img s u 0x110 vs)
    (h : Dispatch img u t a 0x11f 0x124 vs .request requestAddr data)
    (body : Session a .request requestAddr a [] data m.unused z) :
    WriteResult img s vs a requestAddr m.sent [] z
      (Harness.send (Harness.Frame.request data) (rs.map Signal.outcome)) := by
  rw [sendAfterHeader data rs header ok]
  have agree := h.invocation.admits body
  refine ⟨by rw [agree.sent,List.nil_append],by rw [List.append_nil,agree.pending],agree.unused,?_⟩
  have fin := agree.endState
  have low : headerEnd + 16 ≤ (stackPtr u).toNat := by rw [first.sp]; exact room
  dsimp only
  cases result : (Harness.transfer data (m.unused.map Signal.outcome)).status <;> rw [result] at fin
  · have back := h.returned body fin.2 low
    obtain ⟨w,tail,pw,regs⟩ := bodyBranch file back.point
    rw [dword,back.result,ite_eq_right (by decide)] at pw tail
    exact ⟨fin.1,w,tail,advanceBody first back pw tail regs⟩
  · have back := h.returned body fin.2 low
    obtain ⟨w,tail,pw,regs⟩ := bodyBranch file back.point
    rw [dword,back.result,ite_eq_left (by decide)] at pw tail
    exact ⟨fin.1,w,tail,advanceBody first back pw tail regs⟩
  · exact fin

theorem nextWrite [StackModel σ] [UniqueCells σ] (f : Text img ed)
    (room : headerEnd + 16 ≤ (stackPtr s).toNat)
    (buf : Buffer s data) (count : gpr s 14 = word data.length)
    (h : Dispatch img s t a 0xee 0xf3 vs .request headerAddr (Harness.Frame.request data).header)
    (e : Session a .request headerAddr a [] (Harness.Frame.request data).header rs z)
    (ok : (Harness.transfer (Harness.Frame.request data).header
      (rs.map Signal.outcome)).status = .complete) :
    ∃ u w b, Compiled.Cursor sendCode z.state u 0x110 ∧ Advanced img s u 0x110 vs ∧
      Dispatch img u w b 0x11f 0x124 vs .request requestAddr data := by
  have fin := (h.invocation.admits e).endState
  rw [ok] at fin
  have back := h.returned e fin.2 room
  obtain ⟨u,tail,pu,kept,_,status⟩ := headerBranch f.send back.point
  rw [dword,back.result,ite_eq_left (by decide)] at pu tail
  have step := advanceHeader back pu tail kept status
  have bytes := buf.later step.delta (by decide) (by decide)
  obtain ⟨w,b,call⟩ := offerBody f pu bytes ((step.kept 14 (by decide)).trans count)
  exact ⟨u,w,b,tail,step,call⟩

end JobChannel.Controller
