import Kernel.Proofs.SlotModel
import Kernel.Proofs.UserCopyRunStack
import Kernel.Proofs.UserCopyRunAccess

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

slot_rule UserCopy.pushBP
slot_rule UserCopy.setBP
slot_rule UserCopy.push15
slot_rule UserCopy.push14
slot_rule UserCopy.push13
slot_rule UserCopy.push12
slot_rule UserCopy.pushBX
slot_rule UserCopy.popBX
slot_rule UserCopy.pop12
slot_rule UserCopy.pop13
slot_rule UserCopy.pop14
slot_rule UserCopy.pop15
slot_rule UserCopy.popBP
slot_rule UserCopy.returnSite
slot_rule UserCopy.saveAt
slot_rule UserCopy.save
slot_rule UserCopy.saved_frame
slot_rule UserCopy.saved_words
slot_rule UserCopy.Words.frame

namespace UserCopy
open Kernel.Proofs.Direct.UserCopy (PopSites Returned Words)
variable {s ret : Addr} {x y : View}

theorem restoreAt {entry : Addr} (sites : PopSites entry) (pc : y.pc = entry) (sp : y.regs[4] = s)
    (stack : Inside Workspace s 56) (low : ret.toNat < 2^30)
    (words : Words s ret x y.ram) : Cert 7 y (Returned s ret x y) := by
  have area : Inside Inputs s 56 := stack.mono fun _ => Workspace.input
  apply Cert.atPc pc
  slot_step (popBX sites) with [BitVec.add_assoc]
  · simpa [sp] using area.sub 0 8 (by decide)
  slot_step (pop12 sites) with [sp,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  slot_step (pop13 sites) with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  slot_step (pop14 sites) with [BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  slot_step (pop15 sites) with [BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  slot_step (popBP sites) with [BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  refine Cert.retTo (returnSite sites) ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 48 8 (by decide)
  · simpa [View.sp,View.reg] using words.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using words.bx
  · simpa [View.put] using words.r12
  · simpa [View.put] using words.r13
  · simpa [View.put] using words.r14
  · simpa [View.put] using words.r15
  · simpa [View.put] using words.bp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e,f,g⟩ := keep
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]

end UserCopy

slot_rule UserCopy.restore
slot_rule UserCopy.Access.ip205890
slot_rule UserCopy.Access.ip205891
slot_rule UserCopy.Access.ip205894
slot_rule UserCopy.Access.ip205897
slot_rule UserCopy.Access.ip205899
slot_rule UserCopy.Access.ip2058a0
slot_rule UserCopy.Access.ip2058a3
slot_rule UserCopy.Access.ip2058a5
slot_rule UserCopy.Access.ip2058a6
slot_rule UserCopy.Access.ip2058a7
slot_rule UserCopy.Access.ip2058a9
slot_rule UserCopy.Access.ip2058aa

namespace UserCopy.Access
open Kernel.Proofs.Direct.UserCopy.Access (Post carry)
structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x205890
  sp : x.regs[4] = s+8
  stack : Inside Workspace s 16
  fetch : memLoad x.ram (s+8) 64 = ret
  target : ret.toNat < 2^30

end UserCopy.Access

slot_rule UserCopy.Access.Caller.saved
slot_rule UserCopy.Access.Caller.area
slot_rule UserCopy.Access.Caller.read
slot_rule UserCopy.Access.Caller.frame

namespace UserCopy.Access
open Kernel.Proofs.Direct.UserCopy.Access (Post carry)
variable {s ret : Addr} {x : View}

macro "slot_access_entry " "[" args:term,* "]" : tactic => `(tactic|
  (slot_step ip205890 with [$args,*]
   · slot_guard [$args,*]
   slot_step ip205891 with [$args,*]
   slot_step ip205894 with [$args,*]
   refine Cert.jcc ip205897 0x2058a7 0x205899 (by decide) (by decide) (by decide) rfl ?_
   all_goals try direct_normalize))

macro "slot_access_wrap " "[" args:term,* "]" : tactic => `(tactic|
  (slot_step ip205899 with [$args,*]
   slot_step ip2058a0 with [$args,*]
   refine Cert.jcc ip2058a3 0x2058ab 0x2058a5 (by decide) (by decide) (by decide) rfl ?_
   all_goals try direct_normalize))

theorem zero (h : Caller s ret x) (len : x.regs[2] = 0) : Cert 7 x (Post s ret 0 x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => Workspace.input
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  apply Cert.atPc h.pc
  slot_access_entry [off,len]
  simp [test]
  slot_step ip2058a7 with [off]
  slot_step ip2058a9 with [off]
  · exact first
  refine Cert.retTo ip2058aa ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using second
  · simpa [View.sp,View.reg] using h.read
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.frame⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j
    simp [View.put]
  · simp [View.put,Ne.symm keep.1,Ne.symm keep.2.2.2.1,Ne.symm bp]

theorem overflow (h : Caller s ret x) (wrap : 2^64 ≤ x.regs[6].toNat + x.regs[2].toNat) :
    Cert 9 x (Post s ret 0xfffffffffffffff2 x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => Workspace.input
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have ne : x.regs[2] ≠ 0#64 := by
    intro e
    rw [e] at wrap
    have := x.regs[6].isLt
    simp at wrap
    omega
  have fail : ¬ x.regs[2].toNat + x.regs[6].toNat < 2^64 := by omega
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  apply Cert.atPc h.pc
  slot_access_entry [off]
  simp [test,ne]
  slot_access_wrap [off]
  simp only [carry,decide_eq_false fail,Bool.false_eq_true,ite_false]
  slot_step ip2058a5 with [off]
  · exact first
  refine Cert.retTo ip2058a6 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using second
  · simpa [View.sp,View.reg] using h.read
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.frame⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j
    simp [View.put]
  · simp [View.put,Ne.symm keep.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,Ne.symm bp]

end UserCopy.Access
end Kernel.Proofs.Direct.SlotModel
