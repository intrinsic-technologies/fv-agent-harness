import Kernel.Proofs.HighCopyStackTrack
import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.HighCopyPosition
import Kernel.Proofs.HighCopyRanges
import Kernel.Proofs.HighCopyStaged

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Checked.Ena Kernel.Spec.PageTable
open Direct.HighCopy (Stable Log Journal journal Post cost kva kva_high high_stable dma_stable
  RxLog TxLog Staged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace HighCopy

structure Args (s ret dst src : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206e60
  sp : x.regs[4] = s+8
  arg : x.regs[7] = dst
  srcReg : x.regs[6] = src
  len : x.regs[2] = bump n
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure Caller (s ret dst d src a : Addr) (n : Nat) (x : View) : Prop
    extends Args s ret dst src n x where
  input : n ≠ 0 → SlotModel.HighCert.Read x.ram src a n
  area : n ≠ 0 → SlotModel.HighCert.Store x.ram dst d n
  spill : n ≠ 0 → Separate s 8 a n
  disjoint : n ≠ 0 → Separate s 16 d n
  buffers : n ≠ 0 → Separate d n a n

variable {s ret dst d src a : Addr} {n : Nat} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Args.toSlot (h : Args s ret dst src n x) : SlotModel.HighCopy.Args s ret dst src n x :=
  ⟨h.pc,h.sp,h.arg,h.srcReg,h.len,h.stack.mono fun _ => Workspace.slot,h.target,h.fetch⟩

theorem Caller.toSlot (h : Caller s ret dst d src a n x) :
    SlotModel.HighCopy.Caller s ret dst d src a n x :=
  ⟨h.toArgs.toSlot,h.input,h.area,h.spill,h.disjoint,h.buffers⟩

theorem memcpy_checked (h : Caller s ret dst d src a n x) (rd : Stable D a n) (wr : Stable D d n)
    (log : Log J x.ram d a n) : HighCert.Track D J (cost n) x (Post s ret dst d a n x) :=
  memcpy_track h.toSlot h.stack rd wr log

end HighCopy

end Kernel.Proofs.Direct.SlotModel.StackOnly
