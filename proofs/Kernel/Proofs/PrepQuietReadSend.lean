import Kernel.Proofs.PrepQuietReadAccess
import Kernel.Proofs.PrepCopyPipeArea

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)

def copyPC (file : Bool) : Addr := if file then 0x2026e2 else 0x20263e
def copyRet (file : Bool) : Addr := if file then 0x2026e7 else 0x202643
def commitPC (file : Bool) : Addr := if file then 0x2026f6 else 0x20264f
def tests (file : Bool) : Nat := if file then 4 else 3

variable {s : Addr} {x y : View} {file : Bool}

theorem file_args (pc : x.pc = 0x2026d1) :
    Cert 5 x (fun y => y.pc = 0x2026e2 ∧ y.regs[3] = x.regs[0] ∧
      y.regs[7] = x.regs[15] ∧ y.regs[6] = x.regs[14] ∧ y.regs[2] = buf ∧
      y.regs[1] = x.regs[0] ∧ y.regs[4] = x.regs[4] ∧ y.regs[12] = x.regs[12] ∧
      y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2026d1 with []
  slot_step ip2026d4 with []
  slot_step ip2026d9 with []
  slot_step ip2026dc with []
  slot_step ip2026df with []
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩ <;> simp [buf]

structure Sent (file : Bool) (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = s-8
  regs : KeepsRegs [4] x.regs y.regs
  mem : y.ram = memStore x.ram (s-8) (copyRet file)

theorem send (st : Stack s) (pc : x.pc = copyPC file) (sp : x.regs[4] = s) :
    Cert 1 x (Sent file s x) := by
  have room : Inside Workspace (s-8) 8 := st.below 8 (by decide)
  apply Cert.atPc pc
  cases file
  case' false =>
    refine Cert.call ip20263e 0x205b90 0x202643 (by decide) rfl (by decide) rfl ?_ ?_
    · simpa [View.sp,View.reg,sp] using room
  case' true =>
    refine Cert.call ip2026e2 0x205b90 0x2026e7 (by decide) rfl (by decide) rfl ?_ ?_
    · simpa [View.sp,View.reg,sp] using room
  all_goals
    apply Cert.done
    refine ⟨rfl,?_,?_,?_⟩
    · simp [View.put,View.sp,View.reg,sp]
    · intro k hk free
      have ne : 4 ≠ k := fun e => free (by simp [e])
      simp [View.put,ne]
    · simp [View.sp,View.reg,sp,copyRet]

structure Tested (file : Bool) (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then commitPC file else 0x202686
  ax : y.regs[0] = Direct.UserCopy.Leaf.fault
  sp : y.regs[4] = x.regs[4]
  bx : y.regs[3] = x.regs[3]
  r12 : y.regs[12] = x.regs[12]
  mem : y.ram = x.ram

theorem test_copy (pc : x.pc = copyRet file) : Cert (tests file) x (Tested file x) := by
  have check (af : Bool) : condHolds 5#4 (testSpec af x.regs[0] x.regs[0]) = !(x.regs[0] == 0) :=
    Direct.UserCopy.Bulk.test_ne af _
  apply Cert.atPc pc
  cases file
  case' false =>
    slot_step ip202643 with []
    slot_step ip202646 with []
    refine Cert.jcc ip20264d 0x202686 0x20264f (by decide) rfl (by decide) rfl ?_
  case' true =>
    slot_step ip2026e7 with []
    slot_step ip2026ea with []
    slot_step ip2026f1 with []
    refine Cert.jcc ip2026f4 0x202686 0x2026f6 (by decide) rfl (by decide) rfl ?_
  all_goals
    refine .done ⟨?_,?_,?_,?_,?_,rfl⟩
    · simp [StatusFlags.ofRFLAGS_store,check,commitPC]
    all_goals simp [Direct.UserCopy.Leaf.fault]

end Kernel.Proofs.Direct.SlotModel.SysRead
