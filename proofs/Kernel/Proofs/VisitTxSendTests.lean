import Kernel.Proofs.HighCopyIngressNetRxRouteLoop

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Direct.SlotModel.EgressRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y : View} {s : Addr}

theorem stackSlot (stack : Stack s) (off : Nat) (lt : off + 8 ≤ 16) :
    Inside StackOnly.Workspace (s + bump off) 8 := by
  have lo := stack.lo
  have hi := stack.hi
  unfold Inside StackOnly.Workspace bump
  rw [addr_sum _ _ (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

theorem load {x : View} (ip : x.pc = 0x2077e4) : StackOnly.RxRoute.Cert 6 x (Loaded x) := by
  refine StackOnly.RxRoute.Cert.load64Rip (.fixed ip2077e4 rfl rfl rfl) 0x62a988 0x2077eb (by decide +kernel) rfl ip
    (by direct_bounds) ?_
  refine StackOnly.RxRoute.Cert.load64Rip (.fixed ip2077eb rfl rfl rfl) 0x62a990 0x2077f2 (by decide +kernel) rfl rfl
    (by direct_bounds) ?_
  refine .step (.fixed ip2077f2 rfl rfl rfl) rfl rfl (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.EgressRun.limitLoad]
  refine .step (.fixed ip2077f9 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.UserMap.sub64,Direct.Form.sub_value]
  refine .step (.fixed ip2077fc rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  refine .step (.fixed ip207800 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.Form.xor32]
  apply StackOnly.RxRoute.Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp [bytes]
  · simp [frames]
  · simp [bytes]
  · simp [borrow,bytes]
  · intro j hj free
    simp at free
    obtain ⟨a0,a1,a2,a6,a8⟩ := free
    simp [Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a6,Ne.symm a8]

theorem test {x y : View} (h : Loaded x y) : StackOnly.RxRoute.Cert (checks x) y (Tested x) := by
  have di := h.regs 7 (by decide) (by decide)
  have pc : checks x = (if full x.ram then 0 else if borrow x.ram then 2 else 4) + 2 := by
    unfold checks
    split <;> first | rfl | split <;> rfl
  rw [pc]
  apply StackOnly.RxRoute.Cert.atPc h.pc
  refine .step (.fixed ip207802 rfl rfl rfl) rfl rfl (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.EgressRun.limitCmp,h.dx]
  refine StackOnly.RxRoute.Cert.jcc (.fixed ip207809 rfl rfl rfl) 0x20782e 0x20780b (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  change StackOnly.RxRoute.Cert _ ⟨if full x.ram then 0x20782e else 0x20780b,y.regs,_,y.ram⟩ _
  cases a : full x.ram
  · simp only [Bool.false_eq_true,ite_false]
    have count : (if borrow x.ram then 2 else 4) = (if borrow x.ram then 0 else 2) + 2 := by
      split <;> rfl
    rw [count]
    refine .step (.fixed ip20780b rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
    direct_regs [PrepCert.Form.testBytesX,h.r8]
    refine StackOnly.RxRoute.Cert.jcc (.fixed ip20780e rfl rfl rfl) 0x20782e 0x207810 (by decide +kernel) rfl (by decide) rfl ?_
    simp only [StatusFlags.ofRFLAGS_store]
    rw [Direct.EgressRun.test_setb]
    cases b : borrow x.ram
    · simp only [Bool.false_eq_true,ite_false]
      refine .step (.fixed ip207810 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
      direct_regs [Direct.Form.cmp64,h.si,di]
      refine StackOnly.RxRoute.Cert.jcc (.fixed ip207813 rfl rfl rfl) 0x20782e 0x207815 (by decide +kernel) rfl (by decide) rfl ?_
      simp only [StatusFlags.ofRFLAGS_store]
      apply StackOnly.RxRoute.Cert.done
      exact ⟨by simp only [denied,a,b,Bool.false_or]; rfl,h.ax,h.cx,h.dx,h.regs,h.ram⟩
    · simp only [ite_true]
      apply StackOnly.RxRoute.Cert.done
      exact ⟨by simp [denied,a,b],h.ax,h.cx,h.dx,h.regs,h.ram⟩
  · simp only [ite_true]
    apply StackOnly.RxRoute.Cert.done
    exact ⟨by simp [denied,a],h.ax,h.cx,h.dx,h.regs,h.ram⟩

theorem budget_check {x : View} (ip : x.pc = 0x2077e4) :
    StackOnly.RxRoute.Cert (6 + checks x) x (Tested x) :=
  (Budget.load ip).bind fun _ h => Budget.test h

theorem verdict (ip : x.pc = 0x209523) :
    StackOnly.RxRoute.Cert 2 x (fun y =>
      y.pc = (if x.regs[0] = 0 then 0x2095bf else 0x20952c) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply StackOnly.RxRoute.Cert.atPc ip
  refine .step (.fixed ip209523 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.Form.test64]
  refine StackOnly.RxRoute.Cert.jcc32 (.fixed ip209526 rfl rfl rfl) 0x2095bf 0x20952c (by decide +kernel) rfl (by decide) rfl ?_
  apply StackOnly.RxRoute.Cert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rw [Direct.Form.test_equal]
  simp

theorem enter (ip : x.pc = 0x20952c) (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) :
    StackOnly.RxRoute.Cert 4 x (fun y => y = EgressRun.entry x s) := by
  apply StackOnly.RxRoute.Cert.atPc ip
  refine .step (.fixed ip20952c rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.Form.move]
  refine StackOnly.RxRoute.Cert.call (.fixed ip20952f rfl rfl rfl) 0x2077e0 0x209534 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  · simpa [View.sp,View.reg,sp,BitVec.add_sub_cancel,bump] using (stackSlot stack 8 (by decide))
  refine StackOnly.RxRoute.Cert.push (.fixed ip2077e0 rfl rfl rfl) rfl ?_ fun _ => ?_
  all_goals direct_regs [Form.push,shortReg,sp,BitVec.add_sub_cancel]
  · simpa [bump] using stackSlot stack 0 (by decide)
  refine .step (.fixed ip2077e1 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => ?_
  direct_regs [Direct.Form.move]
  apply StackOnly.RxRoute.Cert.done
  simp [EgressRun.entry,View.put]

theorem leave (sp : x.regs[4] = s + 8 + 8) (stack : Stack s)
    (h : Updated (EgressRun.entry x s) y) : StackOnly.RxRoute.Cert 2 y (EgressRun.Returned x s) := by
  have top : y.regs[4] = s := by
    rw [h.regs 4 (by decide) (by decide)]
    simp [EgressRun.entry,View.put]
  have old : memLoad y.ram s 64 = x.regs[5] := by rw [h.ram]; exact (saved x stack).1
  have ret : memLoad y.ram (s+8) 64 = 0x209534 := by rw [h.ram]; exact (saved x stack).2
  have first : Inside Inputs s 8 := stack.first.mono fun _ => Workspace.input
  have second : Inside Inputs (s+8) 8 := stack.second.mono fun _ => Workspace.input
  apply StackOnly.RxRoute.Cert.atPc h.pc
  refine .step (.fixed ip20782e rfl rfl rfl) rfl ?_ (fun _ => trivial) fun _ => ?_
  all_goals direct_regs [Direct.Form.pop,shortReg]
  · rw [top]; exact first
  refine StackOnly.RxRoute.Cert.retTo (.fixed ip20782f rfl rfl rfl) 0x209534 (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,top] using second
  · simpa [View.sp,View.reg,top] using ret
  apply StackOnly.RxRoute.Cert.done
  refine ⟨rfl,by simpa [View.put] using h.ax,?_,h.ram⟩
  intro j hj free
  by_cases j4 : j = 4
  · subst j; simp [View.put,View.sp,View.reg,top,sp]
  by_cases j5 : j = 5
  · subst j; simp [View.put,top,old]
  have same := h.regs j hj (by simp at free ⊢; omega)
  have j7 : j ≠ 7 := by simp at free; omega
  simp [View.put,Ne.symm j4,Ne.symm j5,Ne.symm j7,same,EgressRun.entry]

theorem inc_frame (ip : y.pc = 0x207815) : StackOnly.RxRoute.Cert 1 y (fun z => z = incFrame y) := by
  apply StackOnly.RxRoute.Cert.atPc ip
  exact .step (.fixed ip207815 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => .done rfl

theorem add_bytes (ip : y.pc = 0x20781f) : StackOnly.RxRoute.Cert 1 y (fun z => z = addBytes y) := by
  apply StackOnly.RxRoute.Cert.atPc ip
  exact .step (.fixed ip20781f rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => .done rfl

theorem success (ip : y.pc = 0x207829) : StackOnly.RxRoute.Cert 1 y (fun z => z = approve y) := by
  apply StackOnly.RxRoute.Cert.atPc ip
  exact .step (.fixed ip207829 rfl rfl rfl) rfl trivial (fun _ => trivial) fun _ => .done rfl

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
