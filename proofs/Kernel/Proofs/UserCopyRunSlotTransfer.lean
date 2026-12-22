import Kernel.Proofs.UserCopyRunSuccess
import Kernel.Proofs.UserCopyRunSlotLoop

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace UserCopy.Bulk
open Direct.UserCopy (CallData)
open Direct.UserCopy.Bulk (Cursors loopPC offCall inArg outArg count)

structure Head (m : Ram) (wr : Bool) (i : Fin 16) (s dst src len : Addr) (x : View) : Prop extends
    Cursors s dst src len x where
  pc : x.pc = loopPC wr
  slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val
  data : CallData i s x.ram
  hi : s.toNat + 80 ≤ 0x123fff8
  area : Inside Workspace (s-16) 16
  image : Frame (SlotInit.pages i) m x.ram

structure Calling (wr : Bool) (s dst src len p : Addr) (x z : View) : Prop where
  atCall : ∃ y, ToCopy wr s dst src len p y z
  frame : Frame (offCall s) x.ram z.ram

structure Transfer (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (wr : Bool) (s dst src len p d a : Addr) (x : View) : Prop where
  read : HighCert.Read x.ram (inArg wr src p) a (count wr dst src len)
  write : HighCert.Store x.ram (outArg wr dst p) d (count wr dst src len)
  spill : Separate (s-16) 16 a (count wr dst src len)
  out : Separate (s-16) 16 d (count wr dst src len)
  apart : Separate d (count wr dst src len) a (count wr dst src len)
  source : Direct.HighCopy.Stable D a (count wr dst src len)
  dest : Direct.HighCopy.Stable D d (count wr dst src len)
  log : Direct.HighCopy.Log J x.ram d a (count wr dst src len)

end UserCopy.Bulk

slot_rule UserCopy.Bulk.ToCopy.frame
slot_rule UserCopy.Bulk.Calling.invoke
slot_rule UserCopy.Bulk.Calling.step
slot_rule UserCopy.Bulk.Piece.transfer
slot_rule UserCopy.Bulk.Request.space
slot_rule UserCopy.Bulk.Progress.head
slot_rule UserCopy.Bulk.Progress.done

end Kernel.Proofs.Direct.SlotModel
