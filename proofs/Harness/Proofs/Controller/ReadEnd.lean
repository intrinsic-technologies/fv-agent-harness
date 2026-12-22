import Harness.Proofs.Controller.ReadRoute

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

inductive ReadAction where
  | wait
  | stop (rc : Word)
  | pull
  | parse
  deriving DecidableEq

def ReplyHead.action (r : ReplyHead) : Harness.Finish → ReadAction
  | .waiting => .wait
  | .failed => .stop 2
  | .complete => if r.accept then .pull else .stop (if r.failure then 2 else 1)

def bodyAction : Harness.Finish → ReadAction
  | .waiting => .wait
  | .failed => .stop 2
  | .complete => .parse

structure Stopped (img : ByteArray) (s t : X86.State σ) (v : Word) : Prop where
  point : FrameAt img t 0x79 2 []
  status : gpr t 13 = v
  zero : gpr t 15 = 0
  sp : stackPtr t = driveSP
  delta : Binary.Change s t replyAddr.toNat (driveSP.toNat+8)

def ReadEnd (img : ByteArray) (s a : X86.State σ) (d data : Bytes)
    (x : Word) (z : Stop σ) (t : X86.State σ) : ReadAction → Prop
  | .wait => t = z.state ∧ z.returned = false ∧ Request a .reply x z.state z.sent z.pending
  | .stop rc => z.returned = true ∧ Stopped img s t rc
  | .pull => z.returned = true ∧ BodyCall img s t data
  | .parse => z.returned = true ∧ ParserEntry img s t d data

omit [Separate σ] in
theorem ReadEnd.bodyIff {act : ReadAction} (h : ReadEnd img s a d data x z t act) :
    t.RIP = pcAt 0xb00 ↔ act = .pull := by
  cases act with
  | wait =>
    obtain ⟨rfl,_,req⟩ := h
    rw [req.trap.here.ip]; decide
  | stop rc => rw [h.2.point.rip]; exact iff_of_false (by decide) (by intro h; cases h)
  | pull => exact iff_of_true h.2.entry rfl
  | parse => rw [h.2.point.rip]; decide

theorem endError [StackModel σ] (file : inputMain.found img) (start : Listening img s d)
    (path : Compiled.Cursor inputMain z.state u 0x1b0) (point : Reading img s u 0x1b0)
    (ret : z.returned = true) (bad : gpr u 13 = v) (status : v = 1 ∨ v = 2) :
    ∃ t, ReadRoute z t ∧ Stopped img s t v := by
  obtain ⟨t,exit,pt,code,zero,sp,ch⟩ := skipParse file start point bad status
  exact ⟨t,.leave ret (path.route.join exit.forget) (by rw [Member,pt.rip]; decide),
    pt,code,zero,sp,(point.delta.expand (Nat.le_refl _) (by decide)).then
      (ch.expand (by decide) (Nat.le_refl _))⟩

end JobChannel.Controller
