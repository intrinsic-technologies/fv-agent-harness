import Kernel.Proofs.FsRunReadArgs
import Kernel.Proofs.HighCopySlotTransfers

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World

variable {w : InitialWorld} {x y z : View} {s ret d a v : Addr} {i k n : Nat} {m : Ram}

theorem Destination.area (dst : Destination x i s d) :
    HighCert.Store x.ram x.regs[2] d (length x i) := by
  refine ⟨?_,dst.present⟩
  rcases dst.region with ⟨same,inside⟩ | ⟨high,_⟩
  · exact .inr ⟨same,inside.mono fun _ => .inl⟩
  · exact .inl high

theorem Destination.stable (dst : Destination x i s d) {D : Addr → Prop} (fit : k+n ≤ length x i) :
    Direct.HighCopy.Stable D (d+bump k) n := by
  rcases dst.region with ⟨_,inside⟩ | ⟨high,_⟩
  · exact Direct.HighCopy.input_stable ((inside.sub k n fit).mono fun _ => Workspace.input)
  · exact Direct.HighCopy.high_stable (high.sub k n fit)

theorem Destination.spill (dst : Destination x i s d) (fit : k+n ≤ length x i) :
    Separate s 16 (d+bump k) n := by
  obtain ⟨st,stop,order⟩ := dst.separate
  have cap := dst.area.hi
  unfold Separate bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Destination.away (dst : Destination x i s d) (span : PoolSpan w v a n) :
    Separate d (length x i) a n := by
  have lo := span.start
  have hi := span.stop
  have bound := dst.area.hi
  unfold Separate
  rcases dst.region with ⟨_,inside⟩ | ⟨_,above⟩
  · have := inside.1
    omega
  · omega

theorem Destination.buffers (dst : Destination x i s d) (span : PoolSpan w v a n)
    (fit : k+n ≤ length x i) : Separate (d+bump k) n a n := by
  obtain ⟨stop,bound,order⟩ := dst.away span
  have cap := dst.area.hi
  unfold Separate bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Located.span (h : Located x i s ret d k y) (hi : i < 256) (ne : i ≠ 2)
    (fs : RamfsInv poolWords x.ram) (key : Direct.FsRun.Protected w x.ram)
    (nz : block x i k ≠ 0) : PoolSpan w (virtual x i k) (physical x i k) (part x i k) :=
  data_span fs key hi ne (file_index h.more hi fs) (part_bounds h.more).2.1 nz

theorem read_copy (args : HighCopy.Args s 0x203403 (x.regs[2]+bump k) v n z)
    (dst : Destination x i s d) (fit : k+n ≤ length x i) (span : PoolSpan w v a n)
    (pool : Direct.HighCopy.PoolBacked x.ram)
    (keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome) :
    HighCert.Cert (Direct.HighCopy.cost n) z
      (Direct.HighCopy.Post s 0x203403 (x.regs[2]+bump k) (d+bump k) a n z) := by
  have sep : Separate s 8 a n := by
    have lo := span.start
    have hi := span.stop
    have := args.stack.1
    unfold Separate
    omega
  have call : HighCopy.Caller s 0x203403 (x.regs[2]+bump k) (d+bump k) v a n z :=
    ⟨args,fun _ => (pool.keep keep).span span,fun _ => (dst.area.keep keep).sub k n fit,
      fun _ => sep,fun _ => dst.spill fit,fun _ => dst.buffers span fit⟩
  exact HighCopy.memcpy call (Direct.HighCopy.high_stable span.high) (dst.stable fit)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
