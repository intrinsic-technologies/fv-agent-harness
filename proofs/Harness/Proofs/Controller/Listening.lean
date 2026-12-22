import Harness.Proofs.Controller.FirstSend
import Harness.Proofs.Controller.Storage
import Harness.Proofs.Controller.Rollback
import Harness.Proofs.Controller.ReplyFields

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

structure Listening (img : ByteArray) (s : X86.State σ) (d : Bytes) : Prop where
  point : FrameAt img s 0x133 2 []
  space : Storage s
  buf : Buffer s d
  size : gpr s 15 = word d.length
  io : gpr s 13 = 2
  sp : stackPtr s = driveSP
  bp : gpr s 5 + (-64#64) = stackPtr s

structure Reading (img : ByteArray) (s t : X86.State σ) (i : Nat) : Prop where
  point : FrameAt img t i 2 []
  sp : stackPtr t = driveSP
  keep : ∀ r ∈ persistent, r ≠ 14 → gpr t r = gpr s r
  delta : Binary.Change s t replyAddr.toNat driveSP.toNat

omit [Separate σ] in
theorem Reading.bp (h : Reading img s t i) (start : Listening img s d) :
    gpr t 5 + (-64#64) = stackPtr t := by
  rw [h.keep 5 (by decide) (by decide),start.bp,start.sp,h.sp]

omit [Separate σ] in
theorem Reading.next (h : Reading img s t i) (path : Compiled.Cursor code t u j)
    (same : ∀ r ∈ ([3,4,5,12,15] : List Reg), gpr u r = gpr t r) :
    Reading img s u j := by
  have eq : stackPtr u = stackPtr t := same 4 (by decide)
  refine ⟨h.point.move path eq,eq.trans h.sp,?_,h.delta.then (.still path.mem)⟩
  intro r ok ne
  have mem := (show ∀ r ∈ persistent, r ≠ 14 → r ∈ ([3,4,5,12,15] : List Reg) by decide) r ok ne
  exact (same r mem).trans (h.keep r ok ne)

end JobChannel.Controller
