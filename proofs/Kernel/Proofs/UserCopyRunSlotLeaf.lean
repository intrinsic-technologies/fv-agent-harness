import Kernel.Proofs.UserCopyRunSlotBulk
import Kernel.Proofs.UserCopyRunUAccess
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.IngressRunSlot
import Kernel.Proofs.UserAllocRunSlotCount
import Kernel.Proofs.EgressRunSlot

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

slot_rule PrepCert.Form.move32X_bus
slot_rule PrepMap.test32X_ok
slot_rule UserCopy.mov8_ok
slot_rule UserCopy.mov8X_ok
slot_rule UserCopy.not32X_ok
slot_rule UserCopy.imul32X_ok
slot_rule UserCopy.ip205de4
slot_rule UserCopy.load9
slot_rule UserCopy.invert9
slot_rule UserCopy.test9
slot_rule UserCopy.ip207d67
slot_rule UserCopy.ip207e40
slot_rule UserCopy.ip207d69
slot_rule UserCopy.ip207d71
slot_rule UserCopy.ip207d7b
slot_rule UserCopy.ip207d7d
slot_rule UserCopy.ip207e43
slot_rule UserCopy.ip207e4b
slot_rule UserCopy.ip207e55
slot_rule UserCopy.smallMask
slot_rule UserCopy.hugeMask
slot_rule UserCopy.ip207d00
slot_rule UserCopy.ip207d01
slot_rule UserCopy.ip207d04
slot_rule UserCopy.ip207d07
slot_rule UserCopy.ip207d0b
slot_rule UserCopy.ip207d0d
slot_rule UserCopy.ip207d13
slot_rule UserCopy.ip207d1d
slot_rule UserCopy.ip207d20
slot_rule UserCopy.ip207d26
slot_rule UserCopy.ip207d2e
slot_rule UserCopy.ip207d35
slot_rule UserCopy.ip207d38
slot_rule UserCopy.ip207d3c
slot_rule UserCopy.ip207d46
slot_rule UserCopy.ip207d49
slot_rule UserCopy.ip207d4c
slot_rule UserCopy.ip207d50
slot_rule UserCopy.ip207d5e
slot_rule UserCopy.ip207d61
slot_rule UserCopy.ip207d80
slot_rule UserCopy.ip207d84
slot_rule UserCopy.ip207d92
slot_rule UserCopy.ip207d98
slot_rule UserCopy.ip207d9f
slot_rule UserCopy.ip207da2
slot_rule UserCopy.ip207da4
slot_rule UserCopy.ip207da9
slot_rule UserCopy.ip207db3
slot_rule UserCopy.ip207dbb
slot_rule UserCopy.ip207dd6
slot_rule UserCopy.ip207ddc
slot_rule UserCopy.ip207de0
slot_rule UserCopy.ip207de4
slot_rule UserCopy.ip207de7
slot_rule UserCopy.ip207dee
slot_rule UserCopy.ip207df1
slot_rule UserCopy.ip207df7
slot_rule UserCopy.ip207dfa
slot_rule UserCopy.ip207e00
slot_rule UserCopy.ip207e08
slot_rule UserCopy.ip207e0f
slot_rule UserCopy.ip207e12
slot_rule UserCopy.ip207e16
slot_rule UserCopy.ip207e20
slot_rule UserCopy.ip207e28
slot_rule UserCopy.ip207e3b
slot_rule UserCopy.ip207e3e
slot_rule UserCopy.ip207e60
slot_rule UserCopy.ip207e64
slot_rule UserCopy.ip207e72
slot_rule UserCopy.ip207e74
slot_rule UserCopy.ip207e7b
slot_rule UserCopy.ip207e7e
slot_rule UserCopy.ip207e80
slot_rule UserCopy.ip207e82
slot_rule UserCopy.ip207e83
slot_rule UserCopy.ip207e84
slot_rule UserCopy.ip207e85
slot_rule UserCopy.ip207e86
slot_rule UserCopy.ip207e8d
slot_rule UserCopy.ip207e8e
slot_rule UserCopy.Leaf.ip207dc6
slot_rule UserCopy.Leaf.set_mode
slot_rule UserCopy.Leaf.ip207dbe
slot_rule UserCopy.Leaf.ip207dc4
slot_rule UserCopy.Leaf.ip207dcc
slot_rule UserCopy.Leaf.ip207dd0
slot_rule UserCopy.Leaf.ip207e2c
slot_rule UserCopy.Leaf.ip207d57
slot_rule UserCopy.Leaf.ip207e34

namespace UserCopy.Leaf
open Kernel.Proofs.Direct.UserCopy.Leaf (Exit)

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x207d00
  sp : x.regs[4] = s+8
  stack : Inside Workspace s 16
  fetch : memLoad x.ram (s+8) 64 = ret
  target : ret.toNat < 2^30
end UserCopy.Leaf

slot_rule UserCopy.Leaf.Caller.read
slot_rule UserCopy.Leaf.Caller.frame
slot_rule UserCopy.Leaf.enter
slot_rule UserCopy.Leaf.choose

namespace UserCopy.Leaf
open Kernel.Proofs.Direct.UserCopy.Leaf (Exit)
variable {s ret : Addr} {x y : View}

theorem finish (e : Exit) (h : Caller s ret x) (pc : y.pc = e.pc) (f : Direct.UserCopy.Leaf.Fixed s x y) :
    Cert e.n y (Direct.UserCopy.Access.Post s ret (e.value y) x) := by
  have area : Inside Inputs s 8 := by
    simpa using (h.stack.sub 0 8 (by decide)).mono (Q := Inputs) (fun _ => Workspace.input)
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have fetch : memLoad y.ram (s+8) 64 = ret := f.mem.symm ▸ h.read
  have bp : memLoad y.ram s 64 = x.regs[5] := by
    rw [f.mem,Direct.UserCopy.Leaf.savedBP,word64_at]
  apply Cert.atPc pc
  cases e
  case' success =>
    slot_step ip207e80 with [f.sp]
    slot_step ip207e82 with [f.sp]
    · exact area
    refine Cert.retTo ip207e83 ret h.target rfl ?_ ?_ ?_
  case' unchanged =>
    slot_step ip207e84 with [f.sp]
    · exact area
    refine Cert.retTo ip207e85 ret h.target rfl ?_ ?_ ?_
  case' failure =>
    slot_step ip207e86 with [f.sp]
    slot_step ip207e8d with [f.sp]
    · exact area
    refine Cert.retTo ip207e8e ret h.target rfl ?_ ?_ ?_
  all_goals
    first
    | simpa [View.sp,View.reg] using second
    | simpa [View.sp,View.reg] using fetch
    | apply Cert.done
  all_goals
    refine ⟨rfl,?_,?_,?_,f.mem.symm ▸ h.frame⟩
    · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
    · simp [View.put,Exit.value]
    intro j hj keep
    by_cases jb : j = 5
    · subst j; simp [View.put,bp]
    have k := f.regs j hj (by simp at keep ⊢; grind)
    simp at keep
    simp [View.put,Ne.symm jb,Ne.symm keep.1,Ne.symm keep.2.2.2.1,k]

end UserCopy.Leaf

slot_rule UserCopy.Leaf.probe
slot_rule UserCopy.Leaf.advance
slot_rule UserCopy.Leaf.passed
slot_rule UserCopy.Leaf.Cursor.probe
slot_rule UserCopy.Leaf.After.advance
slot_rule UserCopy.Leaf.After.fail
slot_rule UserCopy.Leaf.After.done
slot_rule UserCopy.Leaf.scan_frame
slot_rule UserCopy.Leaf.scan
slot_rule UserCopy.Leaf.small_table
slot_rule UserCopy.Leaf.capacity
slot_rule UserCopy.Leaf.lower
slot_rule UserCopy.Leaf.upper
slot_rule UserCopy.Leaf.large_table
slot_rule UserCopy.Leaf.align
slot_rule UserCopy.Leaf.Aligned.cursor

end Kernel.Proofs.Direct.SlotModel
