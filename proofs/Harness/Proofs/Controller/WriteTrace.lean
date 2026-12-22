import Harness.Proofs.Controller.SendFrame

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

structure ToCall (s t : X86.State σ) : Prop where
  path : LocalPath sendCode s t
  outside : ¬ Member sendCode t

omit [Separate σ] [DataModel σ] [MemoryModel σ] in
theorem ToCall.unique (h : ToCall s t) (g : ToCall s u) : t = u :=
  h.path.unique g.path h.outside g.outside

omit [Separate σ] [DataModel σ] [MemoryModel σ] in
theorem ToCall.prepend (h : ToCall t u) (path : LocalPath sendCode s t) : ToCall s u :=
  ⟨path.join h.path,h.outside⟩

omit [Separate σ] in
theorem Dispatch.path (h : Dispatch img s t a i j vs pipe x data)
    (inside : (pcAt sendCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt sendCode.base).toNat + sendCode.bytes.length) :
    ToCall s a := by
  have atCall : Member sendCode t := by rw [Member,h.setup.rip]; exact inside
  exact ⟨h.setup.route.join (.cons atCall h.invocation.call.step (.nil _)),
    by rw [Member,h.invocation.call.rip]; decide⟩

inductive WriteTrace (s : X86.State σ) (data : Bytes) (rs : List Signal) :
    X86.State σ → Word → Bytes → Bytes → Stop σ → Prop where
  | header {a : X86.State σ} {z : Stop σ}
      (path : ToCall s a)
      (e : Session a .request headerAddr a [] (Harness.Frame.request data).header rs z)
      (stop : ¬(z.returned = true ∧ gpr z.state 0 = 0)) :
      WriteTrace s data rs a headerAddr [] data z
  | body {a b : X86.State σ} {m z : Stop σ}
      (path : ToCall s a)
      (e : Session a .request headerAddr a [] (Harness.Frame.request data).header rs m)
      (ok : m.returned = true ∧ gpr m.state 0 = 0)
      (second : ToCall m.state b)
      (session : Session b .request requestAddr b [] data m.unused z) :
      WriteTrace s data rs b requestAddr m.sent [] z

theorem WriteTrace.checked [StackModel σ] [UniqueCells σ] (f : Text img ed)
    (ready : AtSend img s vs data) (trace : WriteTrace s data rs a x d raw z) :
    Sent img s vs data rs a x d raw z := by
  obtain ⟨t,head,call⟩ := offerHeader f ready.point ready.high ready.addr ready.head
  cases trace with
  | header path e stop =>
    obtain rfl := path.unique (call.path (by decide))
    exact .header call e stop
  | body path e ok second run =>
    obtain rfl := path.unique (call.path (by decide))
    obtain ⟨u,w,b,tail,advance,next⟩ := nextWrite f ready.high ready.buf ready.count call e
      ((zeroIff (call.invocation.admits e)).mp ok)
    obtain rfl := second.unique ((next.path (by decide)).prepend tail.route)
    exact .body call e ok tail advance next run

theorem WriteTrace.correct [StackModel σ] [UniqueCells σ] (f : Text img ed)
    (ready : AtSend img s vs data) (trace : WriteTrace s data rs a x d raw z) :
    WriteResult img s vs a x d raw z
      (Harness.send (Harness.Frame.request data) (rs.map Signal.outcome)) :=
  (trace.checked f ready).correct f ready

end JobChannel.Controller
