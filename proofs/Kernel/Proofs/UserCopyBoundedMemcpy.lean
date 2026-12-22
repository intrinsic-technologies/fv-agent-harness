import Kernel.Proofs.UserCopyBoundedLoop
import Kernel.Proofs.UserCopyBoundedTrack
import Kernel.Proofs.HighCopySlot

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace HighCert
variable {W D : Addr → Prop} {n : Nat} {x : View} {J : Addr → UInt8 → Prop} {Q : View → Prop}

theorem Track.ofDirect (h : Cert W n x Q) : Track W D J n x Q := by
  induction h with
  | done p => exact .done p
  | step site ip g ok _ ih =>
    exact .step (.direct site) ip g (fun sample _ _ hit low =>
      (low ((ok sample).dest hit).2).elim) ih

end HighCert

namespace HighCopy
structure Args (W : Addr → Prop) (s ret dst src : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206e60
  sp : x.regs[4] = s+8
  arg : x.regs[7] = dst
  srcReg : x.regs[6] = src
  len : x.regs[2] = bump n
  stack : Inside (Workspace W) s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure Caller (W : Addr → Prop) (s ret dst d src a : Addr) (n : Nat) (x : View) : Prop
    extends Args W s ret dst src n x where
  input : n ≠ 0 → SlotModel.HighCert.Read x.ram src a n
  area : n ≠ 0 → SlotModel.HighCert.Store x.ram dst d n
  spill : n ≠ 0 → Separate s 8 a n
  disjoint : n ≠ 0 → Separate s 16 d n
  buffers : n ≠ 0 → Separate d n a n

end HighCopy

bounded_copy_rule PrepCopy.Bus.entry using plain
bounded_copy_rule PrepCopy.Bus.restore using plain
bounded_copy_rule HighCopy.copy_tail using plain
bounded_copy_rule HighCopy.copy_restore using plain
bounded_copy_rule HighCopy.Caller.bound using plain
bounded_copy_rule HighCopy.copy_start_high using plain
bounded_copy_rule HighCert.Track.weaken using plain
bounded_copy_rule HighCert.Track.iterate using plain
bounded_copy_rule HighCert.Track.atPc using plain
bounded_copy_rule HighCopy.copy_cycle using plain
bounded_copy_rule HighCopy.memcpy_track using plain
end Kernel.Proofs.Direct.SlotModel.Bounded
