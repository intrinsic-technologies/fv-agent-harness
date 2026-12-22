import Kernel.Proofs.SlotPhysRandomBytes
import Kernel.Proofs.SlotTrackRandomEntry

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Caller capped)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {x : View}

phys_read RandomRun.toCopy

theorem PhysTrack.RandomRun.zeroToCopy {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (h : Caller x) (empty : x.regs[2] = 0) :
    HighCert.ATrackT C PhysKeep D J 1604 x (Direct.RandomRun.AtCopy x) := by
  refine PhysTrack.stack (m := 1587) (Local.Kernel.Proofs.Direct.SlotModel.RandomRun.start h) fun _ a => ?_
  have len := a.length
  rw [empty] at len
  refine PhysTrack.stack (m := 1580) (UserCopy.Access.zeroK a.caller (by decide) (by decide) len)
    fun _ p => ?_
  refine PhysTrack.stack (m := 1576) (Local.Kernel.Proofs.Direct.SlotModel.RandomRun.checked h a p)
    fun _ q => ?_
  have path := PhysTrack.RandomRun.toCopy (C := C) (D := D) (J := J) q
  rw [empty] at path
  exact path

phys_read RandomRun.fromCopy
phys_read RandomRun.accessGranted
phys_read RandomRun.accessDenied
end Kernel.Proofs.Direct.SlotModel.StackCopy
