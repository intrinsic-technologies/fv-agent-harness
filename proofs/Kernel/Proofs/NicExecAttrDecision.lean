import Kernel.Proofs.NicExecAttrBranch
import Kernel.Proofs.EntryRestoreStringStart

namespace Kernel.Proofs.Direct.NicExec.AttrReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x : View} {r : Regs}

theorem reject (pc : x.pc = 0x2099ae) (sp : x.regs[4] = 0x123fd60)
    (h : NicAdmin.Attr.Saved r x.ram) (bad : x.regs[0].setWidth 32 = 0) :
    GuardCert 11 x (Returned r 0 x) := by
  refine (selectHost pc).bind (m := 8) ?_
  intro y test
  have ip : y.pc = 0x209c19 := by rw [test.pc,Queue.resultPC,ite_eq_left bad]
  have hy : NicAdmin.Attr.Saved r y.ram := by rw [test.ram]; exact h
  refine (restore ip ((test.keep 4 (by decide) (by decide)).trans sp) hy).weaken ?_
  intro z exit
  exact ⟨exit.pc,exit.sp,by rw [exit.ax,test.zero]; rfl,exit.bx,exit.bp,exit.r12,
    exit.r14,exit.r15,exit.ram.trans test.ram⟩

theorem accept (pc : x.pc = 0x2099ae) (sp : x.regs[4] = 0x123fd60)
    (bx : x.regs[3] = 0x123fe98) (cmd : x.regs[15] = 0x123ff18)
    (ok : x.regs[0].setWidth 32 ≠ 0) :
    GuardCert 8 x (fun z => ∃ y, Selected x y ∧ Request y z) := by
  refine (selectHost pc).bind (m := 5) ?_
  intro y test
  have ip : y.pc = 0x2099b9 := by rw [test.pc,Queue.resultPC,ite_eq_right ok]
  exact (request ip ((test.keep 4 (by decide) (by decide)).trans sp)
    ((test.keep 3 (by decide) (by decide)).trans bx)
    ((test.keep 15 (by decide) (by decide)).trans cmd)).weaken fun _ out => ⟨y,test,out⟩

end Kernel.Proofs.Direct.NicExec.AttrReturn

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.AttrReturn.reject
boundary_direction NicExec.AttrReturn.accept
boundary_direction NicExec.AttrReturn.finishMtu
end Kernel.Proofs.Direct.LoaderBoundary.Direction
