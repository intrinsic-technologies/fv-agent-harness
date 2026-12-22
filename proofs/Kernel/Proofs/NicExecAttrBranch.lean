import Kernel.Proofs.NicExecAttrReturnSites
import Kernel.Proofs.NicExecQueueBranch
import Kernel.Proofs.NicAdminAttribute

namespace Kernel.Proofs.Direct.NicExec.AttrReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicAdmin.Probe (Branch near)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y : View} {r : Regs}

theorem hostTest (pc : x.pc = 0x2099b1) :
    GuardCert 2 x (Branch (Queue.resultPC x 0x209c19 0x2099b9) x) := by
  apply GuardCert.atPc pc
  refine .issue ip2099b1 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x2099b3,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine near ip2099b3 0x209c19 0x2099b9 (by decide +kernel) (by decide)
    (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,Queue.resultPC] <;> rfl

structure Selected (x y : View) : Prop where
  pc : y.pc = Queue.resultPC x 0x209c19 0x2099b9
  zero : y.regs[14] = 0
  keep : KeepsRegs [14] x.regs y.regs
  ram : y.ram = x.ram

theorem selectHost (pc : x.pc = 0x2099ae) : GuardCert 3 x (Selected x) := by
  apply GuardCert.atPc pc
  guard_step ip2099ae with [Form.xor32X,Form.xor_bits]
  refine GuardCert.weaken (hostTest rfl) ?_
  intro y h
  refine ⟨?_,?_,?_,h.ram⟩
  · rw [h.pc]
    simp [Queue.resultPC]
  · rw [h.regs]
    simp
  · intro j hj ne
    simp at ne
    rw [h.regs]
    simp [Ne.symm ne]

structure Request (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = 0x123fd58
  di : y.regs[7] = 0x123ff18
  si : y.regs[6] = 0x123fe98
  dx : y.regs[2] = 0xb2d05e00
  cx : y.regs[1] = 0x17d78400
  keep : KeepsRegs [1,2,4,6,7] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fd58 0x2099ce#64

theorem request (pc : x.pc = 0x2099b9) (sp : x.regs[4] = 0x123fd60)
    (bx : x.regs[3] = 0x123fe98) (cmd : x.regs[15] = 0x123ff18) :
    GuardCert 5 x (Request x) := by
  apply GuardCert.atPc pc
  guard_step ip2099b9 with [sp]
  guard_step ip2099be with [cmd]
  guard_step ip2099c1 with [bx]
  guard_step ip2099c4 with [sp]
  refine GuardCert.call ip2099c9 0x209d70 0x2099ce (by decide +kernel)
    (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  · simp [sp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_6 =>
    intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,f⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm f]
  all_goals simp [sp]

structure Returned (r : Regs) (v : BitVec 32) (x y : View) : Prop where
  pc : y.pc = 0x208e96
  sp : y.regs[4] = 0x123fe90
  ax : y.regs[0] = v.setWidth 64
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  ram : y.ram = x.ram

theorem restore (pc : x.pc = 0x209c19) (sp : x.regs[4] = 0x123fd60)
    (h : NicAdmin.Attr.Saved r x.ram) :
    GuardCert 8 x (Returned r (x.regs[14].setWidth 32) x) := by
  apply GuardCert.atPc pc
  guard_step ip209c19 with [Form.move32X]
  guard_step ip209c1c with [sp]
  guard_step ip209c23 with [sp]
  · direct_guard []
  guard_step ip209c24 with [sp]
  · direct_guard []
  guard_step ip209c26 with [sp]
  · direct_guard []
  guard_step ip209c28 with [sp]
  · direct_guard []
  guard_step ip209c2a with [sp]
  · direct_guard []
  refine GuardCert.retTo ip209c2b 0x208e96 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact h.ret
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp
  · exact h.r12
  · exact h.r14
  · exact h.r15

theorem finishMtu (pc : x.pc = 0x209c16) (sp : x.regs[4] = 0x123fd60)
    (h : NicAdmin.Attr.Saved r x.ram) :
    GuardCert 9 x (Returned r (x.regs[0].setWidth 32) x) := by
  apply GuardCert.atPc pc
  guard_step ip209c16 with [Form.move32X]
  refine GuardCert.weaken (restore rfl (by simp [sp]) h) ?_
  intro y out
  exact ⟨out.pc,out.sp,by rw [out.ax]; simp,out.bx,out.bp,out.r12,out.r14,out.r15,out.ram⟩

end Kernel.Proofs.Direct.NicExec.AttrReturn
