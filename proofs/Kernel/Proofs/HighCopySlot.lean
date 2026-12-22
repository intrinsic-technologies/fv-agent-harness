import Kernel.Proofs.HighCopySlotLoop
import Kernel.Proofs.HighCertSlot
import Kernel.Proofs.HighCopy
import Kernel.Proofs.HighCopyZero

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace HighCopy

private theorem argIndex2 : 2 < Int.toNat 32 := by decide
private theorem argIndex4 : 4 < Int.toNat 32 := by decide
private theorem argIndex6 : 6 < Int.toNat 32 := by decide
private theorem argIndex7 : 7 < Int.toNat 32 := by decide

structure Args (s ret dst src : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206e60
  sp : x.regs[4]'argIndex4 = s+8
  arg : x.regs[7]'argIndex7 = dst
  srcReg : x.regs[6]'argIndex6 = src
  len : x.regs[2]'argIndex2 = bump n
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure Caller (s ret dst d src a : Addr) (n : Nat) (x : View) : Prop
    extends Args s ret dst src n x where
  input : n ≠ 0 → HighCert.Read x.ram src a n
  area : n ≠ 0 → HighCert.Store x.ram dst d n
  spill : n ≠ 0 → Separate s 8 a n
  disjoint : n ≠ 0 → Separate s 16 d n
  buffers : n ≠ 0 → Separate d n a n

end HighCopy

slot_rule HighCopy.Caller.bound
slot_rule HighCopy.copy_start_high
slot_rule HighCopy.copy_cycle
slot_rule HighCopy.memcpy_track
slot_rule HighCopy.memcpy

end Kernel.Proofs.Direct.SlotModel
