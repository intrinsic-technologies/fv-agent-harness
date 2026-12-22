import Harness.Proofs.Controller.ReadEnd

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
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}
variable [Separate σ]
variable [StackModel σ]

theorem Listening.headerStep [UniqueCells σ] (start : Listening img s d)
    (f : Text img ed) (file : inputMain.found img)
    (h : Dispatch img s t a 0x141 0x146 [] .reply headerAddr r.bytes)
    (e : Session a .reply headerAddr a [] r.bytes rs z)
    (len : r.accept → data.length = r.size) :
    ∃ b, ReadRoute z b ∧ ReadEnd img s a d data headerAddr z b
      (r.action (Harness.transfer r.bytes (rs.map Signal.outcome)).status) := by
  have ret := (h.invocation.admits e).endState
  cases ok : (Harness.transfer r.bytes (rs.map Signal.outcome)).status <;> rw [ok] at ret
  · obtain ⟨u,path,point,status,length,items⟩ := start.checked file h e ok
    by_cases valid : r.accept
    · rw [ite_eq_left valid] at path point
      obtain ⟨w,b,call⟩ := pull file f start point length valid (len valid)
      rw [ReplyHead.action,ite_eq_left valid]
      exact ⟨b,call.path path ret.1,ret.1,⟨by rw [len valid]; exact valid.2,u,w,point,items,call⟩⟩
    · rw [ite_eq_right valid] at path point
      obtain ⟨b,exit,stop⟩ := endError file start path point ret.1 status (by split <;> simp)
      rw [ReplyHead.action,ite_eq_right valid]
      exact ⟨b,exit,ret.1,stop⟩
  · obtain ⟨u,path,point,status,_⟩ := start.failed file h e ok
    obtain ⟨b,exit,stop⟩ := endError file start path point ret.1 status (.inr rfl)
    exact ⟨b,exit,ret.1,stop⟩
  · exact ⟨z.state,.pause ret.1,rfl,ret⟩

theorem BodyCall.step (h : BodyCall img s a data) (start : Listening img s d)
    (file : inputMain.found img) (e : Session a .reply replyAddr a [] data rs z) :
    ∃ b, ReadRoute z b ∧ ReadEnd img s a d data replyAddr z b
      (bodyAction (Harness.transfer data (rs.map Signal.outcome)).status) := by
  obtain ⟨u,t,point,items,call⟩ := h.valid
  have ret := (call.call.admits e).endState
  cases ok : (Harness.transfer data (rs.map Signal.outcome)).status <;> rw [ok] at ret
  · obtain ⟨b,path,parse⟩ := call.toParser file start point items e h.fits ok
    exact ⟨b,.leave ret.1 path.forget (by rw [Member,parse.point.rip]; decide),ret.1,parse⟩
  · obtain ⟨_,path,next,status,_,_⟩ := call.restore file start point items e h.fits.2 ret.2 (.inr rfl)
    obtain ⟨b,exit,stop⟩ := endError file start path next ret.1 status (.inr rfl)
    exact ⟨b,exit,ret.1,stop⟩
  · exact ⟨z.state,.pause ret.1,rfl,ret⟩

end JobChannel.Controller
