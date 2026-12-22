import Kernel.Proofs.UserCopyRunSlotTransfer
import Kernel.Proofs.UserCopyRunStrTranslate

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule UserCopy.Str.ip205dbd
slot_rule UserCopy.Str.ip205dbe
slot_rule UserCopy.Str.ip205dc2
slot_rule UserCopy.Str.ip205dc9
slot_rule UserCopy.Str.ip205dcc
slot_rule UserCopy.Str.ip205e64
slot_rule UserCopy.Str.ip205dd2
slot_rule UserCopy.Str.ip205dd5
slot_rule UserCopy.Str.ip205dd8
slot_rule UserCopy.Str.ip205de0
slot_rule UserCopy.Str.ip205deb
slot_rule UserCopy.Str.ip205ded
slot_rule UserCopy.Str.ip205df0
slot_rule UserCopy.Str.ip205df7
slot_rule UserCopy.Str.ip205dfc
slot_rule UserCopy.Str.ip205dff
slot_rule UserCopy.Str.ip205e01
slot_rule UserCopy.Str.ip205e04
slot_rule UserCopy.Str.ip205e08
slot_rule UserCopy.Str.ip205e12
slot_rule UserCopy.Str.ip205e15
slot_rule UserCopy.Str.ip205e18
slot_rule UserCopy.Str.ip205e1f
slot_rule UserCopy.Str.ip205e23
slot_rule UserCopy.Str.ip205e26
slot_rule UserCopy.Str.ip205e2d
slot_rule UserCopy.Str.ip205e33
slot_rule UserCopy.Str.ip205e35
slot_rule UserCopy.Str.ip205e40
slot_rule UserCopy.Str.ip205e47
slot_rule UserCopy.Str.ip205e4e
slot_rule UserCopy.Str.ip205e50
slot_rule UserCopy.Str.ip205e53
slot_rule UserCopy.Str.ip205e56
slot_rule UserCopy.Str.ip205e58
slot_rule UserCopy.Str.ip205e5f
slot_rule UserCopy.Str.ip205e61
slot_rule UserCopy.Str.ip205ddd
slot_rule UserCopy.Str.ip205e4c
slot_rule UserCopy.Str.ip205df4
slot_rule UserCopy.Str.ip205e28
slot_rule UserCopy.Str.ip205e2a
slot_rule UserCopy.Str.ip205e31
slot_rule UserCopy.Str.local_frame
slot_rule UserCopy.Str.frame
slot_rule UserCopy.Str.words
slot_rule UserCopy.Str.branch
slot_rule UserCopy.Str.start
slot_rule UserCopy.Str.finish
slot_rule UserCopy.Str.zero
slot_rule UserCopy.Str.begin_loop
slot_rule UserCopy.Str.advance
slot_rule UserCopy.Str.exhausted
slot_rule UserCopy.Str.fault
slot_rule UserCopy.Str.back
slot_rule UserCopy.Str.lookup
slot_rule UserCopy.Str.direct_map
slot_rule UserCopy.Str.read_track
namespace UserCopy.Str
open Direct.UserCopy.Str (Live Stored test_byte test_result)
variable {i : Fin 16} {s k : Addr} {x y : View} {v : BitVec 8}

theorem store (pc : y.pc = 0x205e1f) (a : Live i s k x y)
    (byte : y.regs[1].setWidth 8 = v)
    (stack : Inside Workspace s 64) (ptr : memLoad y.ram s 64 = x.regs[6])
    (out : Inside Workspace (x.regs[6]+k) 1) : Cert 8 y (Stored i s k v x y) := by
  have inp : Inside Inputs s 8 := by
    simpa using (stack.sub 0 8 (by decide)).mono (Q := Inputs) (fun _ => Workspace.input)
  have off : y.regs[5]+0xffffffffffffffd0#64 = s := by rw [a.bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  slot_step ip205e1f with [off,ptr]
  · exact inp
  slot_step ip205e23 with [a.pos,byte]
  · exact out
  slot_step ip205e26 with []
  slot_step ip205e28 with [Direct.PrepCert.Form.testBytes,byte]
  slot_step ip205e2a with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite,test_byte]
  slot_step ip205e2d with [Direct.Form.cmov64,test_byte,a.pos]
  slot_step ip205e31 with [Direct.PrepMap.test32]
  refine Cert.jcc ip205e33 0x205e50 0x205e35 (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [a.sp,a.bp,a.slot,a.va,a.len,a.pos,test_result]
  all_goals intro eq; simp [eq]

end UserCopy.Str
slot_rule UserCopy.Str.nul

end Kernel.Proofs.Direct.SlotModel
