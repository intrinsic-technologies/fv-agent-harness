import Kernel.Proofs.FsRunReadCall
import Kernel.Proofs.FsRunReadProgress

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World

variable {x y u z : View} {s d ret pc src ra : Addr} {i k : Nat} {w : InitialWorld}

theorem Called.frame (c : Called x i k s y pc src ra u) (st : Stack s)
    (fr : Frame (Direct.HighCopy.outside s (d+bump k) (part x i k)) u.ram z.ram) :
    Frame (chunkFrame s d k (part x i k)) y.ram z.ram := by
  have lo := st.lo
  have hi := st.hi
  have area : Inside Direct.Workspace s 16 :=
    ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩
  exact Direct.HighCopy.call_frame area c.ram fr

theorem Called.source (c : Called x i k s y pc src ra u)
    (h : Located x i s ret d k y) (st : Stack s) (dst : Destination x i s d)
    (span : PoolSpan w (virtual x i k) (physical x i k) (part x i k)) :
    Frame (Window (physical x i k).toNat (part x i k)) x.ram u.ram := by
  obtain ⟨_,_,apart⟩ := dst.away span
  have lo := span.start
  have hi := st.hi
  have fit := (part_bounds h.more).2.2
  have add : (s+8).toNat = s.toNat+8 := addr_sum s 8 (by omega)
  rw [c.ram]
  apply Frame.afterWrite
  · apply h.data.frame.mono
    intro p hp
    unfold Window at hp
    unfold outside Window
    omega
  · omega
  · intro p hp
    unfold Window at hp
    omega

theorem copied_bytes (c : Called x i k s y 0x206e60 (virtual x i k) 0x203403 u)
    (h : Located x i s ret d k y) (st : Stack s) (dst : Destination x i s d)
    (span : PoolSpan w (virtual x i k) (physical x i k) (part x i k))
    (nz : block x i k ≠ 0)
    (cp : Direct.PrepCopy.Copied u.ram z.ram (d+bump k) (physical x i k) (part x i k)) :
    chunkBytes x i k (part x i k) d z.ram := by
  intro j hj
  have stop := span.stop
  have in_range : Window (physical x i k).toNat (part x i k) (physical x i k+bump j) := by
    unfold Window bump
    rw [addr_sum _ _ (by omega)]
    omega
  rw [cp j hj,c.source h st dst span _ in_range,file_chunk h.more hj,ite_eq_right nz]
  rfl

theorem filled_bytes (c : Called x i k s y 0x206ef0 0 0x20344d u)
    (h : Located x i s ret d k y) (zero : block x i k = 0)
    (fill : Bytes z.ram (d+bump k).toNat (part x i k) (fun _ => Direct.Fill.value u)) :
    chunkBytes x i k (part x i k) d z.ram := by
  intro j hj
  have val : Direct.Fill.value u = 0 := by unfold Direct.Fill.value; rw [c.srcReg]; rfl
  have byte := fill j hj
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,val] at byte
  rw [file_chunk h.more hj,ite_eq_left zero]
  exact byte

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
