import Harness.Proofs.Controller.HeaderResult
import Harness.Proofs.Controller.BodyResult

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

structure AtSend (img : ByteArray) (s : X86.State σ) (vs : List Word) (data : Bytes) : Prop where
  point : FrameAt img s 0xe4 2 vs
  high : headerEnd + 16 ≤ (stackPtr s).toNat
  buf : Buffer s data
  count : gpr s 14 = word data.length
  addr : gpr s 6 = headerAddr
  head : Resident s.external headerAddr (Harness.Frame.request data).header

inductive Sent (img : ByteArray) (s : X86.State σ) (vs : List Word) (data : Bytes)
    (rs : List Signal) : X86.State σ → Word → Bytes → Bytes → Stop σ → Prop where
  | header {t a : X86.State σ} {z : Stop σ}
      (call : Dispatch img s t a 0xee 0xf3 vs .request headerAddr (Harness.Frame.request data).header)
      (e : Session a .request headerAddr a [] (Harness.Frame.request data).header rs z)
      (stop : ¬(z.returned = true ∧ gpr z.state 0 = 0)) :
      Sent img s vs data rs a headerAddr [] data z
  | body {t a u w b : X86.State σ} {m z : Stop σ}
      (call : Dispatch img s t a 0xee 0xf3 vs .request headerAddr (Harness.Frame.request data).header)
      (e : Session a .request headerAddr a [] (Harness.Frame.request data).header rs m)
      (ok : m.returned = true ∧ gpr m.state 0 = 0)
      (tail : Compiled.Cursor sendCode m.state u 0x110)
      (advance : Advanced img s u 0x110 vs)
      (next : Dispatch img u w b 0x11f 0x124 vs .request requestAddr data)
      (session : Session b .request requestAddr b [] data m.unused z) :
      Sent img s vs data rs b requestAddr m.sent [] z

omit [Separate σ] in
theorem zeroIff (h : Agrees a pipe x [] out z) :
    (z.returned = true ∧ gpr z.state 0 = 0) ↔ out.status = .complete := by
  have fin := h.endState
  cases eq : out.status <;> rw [eq] at fin
  · exact ⟨fun _ => rfl,fun _ => ⟨fin.1,fin.2.value⟩⟩
  · have val := fin.2.value
    rw [val]; simp
  · have waiting := fin.1
    simp [waiting]

theorem Sent.correct (f : Text img ed) (ready : AtSend img s vs data)
    (sent : Sent img s vs data rs a x d raw z) :
    WriteResult img s vs a x d raw z
      (Harness.send (Harness.Frame.request data) (rs.map Signal.outcome)) := by
  cases sent with
  | header call e stop =>
    exact stopHeader f.send ready.high call e (fun h => stop ((zeroIff (call.invocation.admits e)).mpr h))
  | body call e ok _ advance next run =>
    have first := call.invocation.admits e
    exact finishBody f.send ready.high first ((zeroIff first).mp ok) advance next run

end JobChannel.Controller
