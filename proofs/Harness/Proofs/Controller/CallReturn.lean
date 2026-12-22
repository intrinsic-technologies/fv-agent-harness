import Harness.Proofs.Controller.Invocation
import Harness.Proofs.Broker.WriteFrame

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

structure Back (img : ByteArray) (s t : X86.State σ) (j : Nat) (vs : List Word)
    (lo : Nat) (v : Word) : Prop where
  point : FrameAt img t j 2 vs
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  delta : Binary.Change s t lo (stackPtr s).toNat
  result : gpr t 0 = v

omit [DataModel σ] in
theorem returnSaved (ret : CoreTransfer.Returned s t v) : Kept s t := by
  intro r ok
  by_cases bp : r = 5
  · exact bp.symm ▸ ret.rbp
  exact ret.rest r ((show ∀ j ∈ preserved, j ≠ 5 → j ∈ saves by decide) r ok bp)

theorem Invocation.back [Separate σ] (h : Invocation img s a i j vs pipe x data)
    (e : Session a pipe x a [] data rs z)
    (ret : CoreTransfer.Returned a z.state v)
    (under : 0x100001000 ≤ lo) (low : lo + 16 ≤ (stackPtr s).toNat)
    (buf : pipe.writes = false → lo ≤ x.toNat ∧ x.toNat + data.length ≤ (stackPtr s).toNat) :
    Back img s z.state j vs lo v := by
  have sp : stackPtr z.state = stackPtr s := by
    rw [ret.rsp,h.call.sp,pushAddr,BitVec.sub_add_cancel]
  have ch := h.effect e low buf
  have point := h.start.updated ch under (Nat.le_refl _) ret.ready (ret.rip.trans h.enter.bank.top) sp
  exact ⟨point,sp,thenKept (singleKept h.call.keep) (returnSaved ret),ch,ret.value⟩

end JobChannel.Controller
