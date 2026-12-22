import Harness.Proofs.Controller.ParserEntry
import Harness.Proofs.Controller.WriteTrace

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

inductive ReadRoute (z : Stop σ) : X86.State σ → Prop where
  | pause (h : z.returned = false) : ReadRoute z z.state
  | leave (h : z.returned = true) {t : X86.State σ}
      (steps : LocalPath inputMain z.state t) (exit : ¬ Member inputMain t) : ReadRoute z t

omit [Separate σ] in
theorem Pull.path (h : Pull img s t a data) (head : Compiled.Cursor inputMain z.state s 0x183)
    (done : z.returned = true) : ReadRoute z a :=
  .leave done ((head.join h.setup).route.join
    (.cons (by rw [Member,h.setup.rip]; decide) h.call.call.step (.nil _)))
    (by rw [Member,h.call.call.rip]; decide)

inductive ReadTrace (s : X86.State σ) (r : ReplyHead) (data : Bytes) (rs : List Signal) :
    X86.State σ → Word → Bytes → Stop σ → X86.State σ → Prop where
  | header {a t : X86.State σ} {z : Stop σ}
      (path : ToCall s a)
      (e : Session a .reply headerAddr a [] r.bytes rs z)
      (exit : ReadRoute z t) (last : t.RIP ≠ pcAt 0xb00) :
      ReadTrace s r data rs a headerAddr [] z t
  | body {a b t : X86.State σ} {m z : Stop σ}
      (path : ToCall s a)
      (e : Session a .reply headerAddr a [] r.bytes rs m)
      (second : ReadRoute m b) (next : b.RIP = pcAt 0xb00)
      (session : Session b .reply replyAddr b [] data m.unused z)
      (exit : ReadRoute z t) :
      ReadTrace s r data rs b replyAddr m.sent z t

structure BodyCall (img : ByteArray) (s a : X86.State σ) (data : Bytes) : Prop where
  fits : JobChannel.fits replyMax data.length
  valid : ∃ u t, Reading img s u 0x183 ∧ gpr u 14 = itemsAddr ∧ Pull img u t a data

omit [Separate σ] in
theorem BodyCall.entry (h : BodyCall img s a data) : a.RIP = pcAt 0xb00 := by
  obtain ⟨_,_,_,_,h⟩ := h.valid
  exact h.call.call.rip

end JobChannel.Controller
