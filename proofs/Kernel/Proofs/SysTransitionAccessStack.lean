import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.UserCopyRunSlotBulk

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Access
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
open _root_.Kernel.Proofs.Direct.UserCopy.Access (Post carry Tail result)
open _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.Access
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s ret : Addr} {x : View}

theorem sretTo {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    (site : SlotModel.Site pc Direct.Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : SCert n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) : SCert (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => InStack.nil)
    (tame_auto site bool_true_rfl mxField_rfl) fun _ => ?_
  change SCert n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]; exact cont

theorem zeroK (h : SlotModel.UserCopy.Access.Caller s ret x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+16 ≤ 0x123fff8) (len : x.regs[2] = 0) : SCert 7 x (Post s ret 0 x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => Workspace.input
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  apply SCert.atPc h.pc
  s_store ip205890 tame (tame_pc (by decide) mxField_rfl) with [off,len]
  · slot_guard [off,len]
  · in_stack [off,len]
  s_step ip205891 with [off,len]
  s_step ip205894 with [off,len]
  refine Rules.jcc ip205897 0x2058a7 0x205899 (by decide) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp [test]
  s_step ip2058a7 with [off]
  s_step ip2058a9 with [off]
  · exact first
  refine sretTo ip2058aa ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using second
  · simpa [View.sp,View.reg] using h.read
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,h.frame⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j
    simp [View.put]
  · simp [View.put,Ne.symm keep.1,Ne.symm keep.2.2.2.1,Ne.symm bp]

theorem overflowK (h : SlotModel.UserCopy.Access.Caller s ret x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+16 ≤ 0x123fff8) (wrap : 2^64 ≤ x.regs[6].toNat + x.regs[2].toNat) :
    SCert 9 x (Post s ret 0xfffffffffffffff2 x) := by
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
  apply SCert.atPc h.pc
  s_store ip205890 tame (tame_pc (by decide) mxField_rfl) with [off]
  · slot_guard [off]
  · in_stack [off]
  s_step ip205891 with [off]
  s_step ip205894 with [off]
  refine Rules.jcc ip205897 0x2058a7 0x205899 (by decide) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp [test,ne]
  s_step ip205899 with [off]
  s_step ip2058a0 with [off]
  refine Rules.jcc ip2058a3 0x2058ab 0x2058a5 (by decide) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp only [carry,decide_eq_false fail,Bool.false_eq_true,ite_false]
  s_step ip2058a5 with [off]
  · exact first
  refine sretTo ip2058a6 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using second
  · simpa [View.sp,View.reg] using h.read
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,h.frame⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j
    simp [View.put]
  · simp [View.put,Ne.symm keep.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,Ne.symm bp]

theorem tailK {i : Fin 16} {s ret : Addr} {x : View} (h : SlotModel.UserCopy.Access.Caller s ret x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+16 ≤ 0x123fff8)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (ne : x.regs[2] ≠ 0)
    (fit : x.regs[6].toNat+x.regs[2].toNat < 2^64) : SCert 13 x (Tail i s ret x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => Workspace.input
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  have nz : x.regs[2] ≠ 0#64 := ne
  have good : x.regs[2].toNat + x.regs[6].toNat < 2^64 := by omega
  apply SCert.atPc h.pc
  s_store ip205890 tame (tame_pc (by decide) mxField_rfl) with [off]
  · slot_guard [off]
  · in_stack [off]
  s_step ip205891 with [off]
  s_step ip205894 with [off]
  refine Rules.jcc ip205897 0x2058a7 0x205899 (by decide) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp [test,nz]
  s_step ip205899 with [off]
  s_step ip2058a0 with [off]
  refine Rules.jcc ip2058a3 0x2058ab 0x2058a5 (by decide) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp only [carry,decide_eq_true good,ite_true]
  s_step _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.ip2058ab with [proc]
  s_step _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.ip2058b0 with [proc,Direct.UserMap.sub64,Direct.Form.sub_value]
  s_step _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.ip2058b3 with [proc]
  s_step _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.ip2058b7 with [Direct.UserMap.imul32Imm32,Direct.Form.mul_value,
    Direct.UserMap.proc_slot32]
  s_step _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.ip2058bd with [off]
  · exact first
  s_jump _root_.Kernel.Proofs.Direct.SlotModel.UserCopy.ip2058be to 0x207d00
  apply SCert.done
  refine ⟨rfl,?_,h.read,?_,?_,?_,?_,?_,h.frame⟩
  · simp
  · simp
  · simp
  · simp
    exact BitVec.add_comm _ _
  · simp
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j; simp
  by_cases sp : j = 4
  · subst j; simp [h.sp]
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2,Ne.symm bp,Ne.symm sp]

theorem uaccess_frame (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {s ret x}, SlotModel.UserCopy.Access.Request m wr i va len s ret x →
      SCert n x (Post s ret (result m wr i va len) x) := by
  unfold result
  by_cases ne : len = 0
  · rw [ite_eq_left ne]
    exact ⟨7,fun h => zeroK h.toCaller h.lo h.hi (h.size.trans ne)⟩
  rw [ite_eq_right ne]
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [ite_eq_left wrap]
    exact ⟨9,fun h => overflowK h.toCaller h.lo h.hi (by rw [h.start,h.size]; exact wrap)⟩
  rw [ite_eq_right wrap]
  have fit := Nat.lt_of_not_ge wrap
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Leaf.check_leaves m wr i
    (_root_.Kernel.Proofs.Direct.UserCopy.Access.nonempty ne fit)
  refine ⟨13 + n,?_⟩
  intro s ret x h
  have nz : x.regs[2] ≠ 0 := by rw [h.size]; exact ne
  refine (tailK h.toCaller h.lo h.hi h.proc nz (by rw [h.start,h.size]; exact fit)).bind ?_
  intro y a
  exact (run (h.leaf a)).weaken fun _ p => a.finish p

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Access
