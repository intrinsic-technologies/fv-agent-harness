import Harness.Proofs.Controller.ReadResult

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller

open JobChannel.Harness

variable {r : ReplyHead} {data : Bytes} {rs : List Outcome}

theorem ReplyHead.frame (h : r.accept) (len : data.length = r.size) :
    r.bytes ++ data = (Frame.reply data).bytes ∧ (Frame.reply data).ok .reply := by
  constructor
  · simp only [Frame.bytes,Frame.reply,Frame.header,ReplyHead.bytes,len,h.1]
  · exact decide_eq_true (show ((0x11 : UInt8) = 0x11 ∧ JobChannel.fits replyMax data.length) ∨
      ((0x11 : UInt8) = 0x12 ∧ data.length = 0) from Or.inl ⟨rfl,len.symm ▸ h.2⟩)

end JobChannel.Controller
