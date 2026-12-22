import Harness.Proofs.Controller.RequestCalls
import Harness.Proofs.Controller.CallReturn
import Harness.Proofs.Controller.Decisions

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
variable [Separate σ]

theorem Dispatch.returned (h : Dispatch img s t a i j vs .request x data)
    (e : Session a .request x a [] data rs z)
    (ret : CoreTransfer.Returned a z.state v)
    (low : headerEnd + 16 ≤ (stackPtr s).toNat) :
    Back img s z.state j vs headerEnd v := by
  have back := h.invocation.back e ret (lo := headerEnd) (by decide)
    (by rw [h.same]; exact low) (by intro h; contradiction)
  have delta := back.delta
  rw [h.same] at delta
  exact ⟨back.point,back.sp.trans h.same,thenKept h.kept back.saved,
    (Binary.Change.still h.setup.mem).then delta,back.result⟩

def persistent : List Reg := [3,5,12,14,15]

structure Advanced (img : ByteArray) (s t : X86.State σ) (j : Nat) (vs : List Word) : Prop where
  point : FrameAt img t j 2 vs
  sp : stackPtr t = stackPtr s
  kept : ∀ r ∈ persistent, gpr t r = gpr s r
  delta : Binary.Change s t headerEnd (stackPtr s).toNat
  status : gpr t 13 = 2

omit [Separate σ] in
theorem advanceHeader (back : Back img s t 0xf3 vs headerEnd v)
    (p : FrameAt img u j 2 vs) (go : Compiled.Cursor sendCode t u j)
    (keep : Keep t u [0,1,13]) (status : gpr u 13 = 2) : Advanced img s u j vs := by
  refine ⟨p,(show stackPtr u = stackPtr t from keep 4 (by decide)).trans back.sp,?_,
    back.delta.then (.still go.mem),status⟩
  intro r member
  have m := (show ∀ r ∈ persistent, r ∉ ([0,1,13] : List Reg) ∧ r ∈ preserved by decide) r member
  exact (keep r m.1).trans (back.saved r m.2)

omit [Separate σ] in
theorem advanceBody (start : Advanced img s a 0x110 vs)
    (back : Back img a t 0x124 vs headerEnd v) (p : FrameAt img u j 2 vs)
    (go : Compiled.Cursor sendCode t u j) (eq : gpr u = gpr t) : Advanced img s u j vs := by
  have change := back.delta
  rw [start.sp] at change
  refine ⟨p,?_,?_,(start.delta.then change).then (.still go.mem),?_⟩
  · change gpr u 4 = _
    rw [eq]; exact back.sp.trans start.sp
  · intro r ok
    rw [eq]
    exact (back.saved r ((show persistent ⊆ preserved by decide) ok)).trans (start.kept r ok)
  · rw [eq,back.saved 13 (by decide),start.status]

end JobChannel.Controller
