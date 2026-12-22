import Harness.Proofs.Controller.AppendCheck
import Harness.Proofs.Controller.AppendBody
import Harness.Proofs.Controller.AppendStores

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

structure EndAt (origin s : X86.State σ) (pos n : Nat) : Prop where
  keep : Steady origin s
  start : gpr s 1 = word pos
  arg : dword s 6 = word32 n

variable [DataModel σ] [Separate σ]

theorem finish (file : appendCode.found img) (p : Placed img s 0x4a5)
    (h : EndAt origin s pos n) (fit : pos+n ≤ maxRequest)
    (write : DataWritable s usedAddr 4) :
    ∃ t, Placed img t 0x4b2 ∧ Compiled.Route appendCode s t ∧ Steady origin t ∧
      gpr t 0 = 1 ∧ Binary.Change s t usedAddr.toNat (usedAddr.toNat+4) ∧
      memLoad t.external usedAddr 32 = word32 (pos+n) := by
  obtain ⟨a,pa,ea⟩ := at4a5 (Compiled.start (p.site file))
  have room := (Binary.Change.still (lo := 0) (hi := 0) pa.mem).write write
  obtain ⟨b,w⟩ := at4a7 pa.toSite room
  have pb := (p.advance pa).modified w.change (by decide) w.ready w.rip
  obtain ⟨t,pt,et⟩ := at4ad (Compiled.start (pb.site file))
  have value : dword a 1 = word32 (pos+n) := by
    unfold maxRequest at fit
    have used : dword s 1 = word32 pos := by rw [dword,h.start,shrink32 (by omega)]
    rw [dword,ea,used,h.arg]
    change (((word32 pos + word32 n).setWidth 64).setWidth 32) = _
    rw [show word32 pos + word32 n = word32 (pos+n) from (BitVec.ofNat_add ..).symm,
      widen32 (by omega),shrink32 (by omega)]
  refine ⟨t,pb.advance pt,(w.recorded pa).join pt.encoded,((h.keep.write ea).same w.regs).write et,
    by rw [et]; rfl,((Binary.Change.still pa.mem).then w.change).then (.still pt.mem),?_⟩
  rw [pt.mem,w.mem,← value]
  exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.access.mem w.access.low

end JobChannel.Controller
