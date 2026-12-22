import Kernel.Proofs.FlowCertSubmitDispatch
import Kernel.Proofs.FlowCertSubmitSqSites

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

structure SubmitRoute (pc cx : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  ax : y.regs[0] = 0
  count : y.regs[1] = cx
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {pc cx : Addr}

theorem SubmitRoute.before {z : View} (h : SubmitRoute pc cx y z)
    (regs : KeepsRegs [0,1] x.regs y.regs) (ram : y.ram = x.ram) : SubmitRoute pc cx x z :=
  ⟨h.ip,h.ax,h.count,regs.trans h.regs,h.ram.trans ram⟩

theorem submitSqIndex (ip : x.pc = 0x209f77) (bx : x.regs[3] = 0x123fed8)
    (idx : memLoad x.ram 0x123fee0 16 = 0) : GuardCert 3 x (SubmitRoute 0x209f90 x.regs[1] x) := by
  apply GuardCert.atPc ip
  refine .issue ip209f77 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.regs[3]+8) 2
    rw [bx]
    direct_guard []
  change GuardCert 2 ⟨0x209f7b,x.put 0 ((memLoad x.ram (x.regs[3]+8) 16).setWidth 64),
    x.flags,x.ram⟩ _
  rw [bx,show (0x123fed8 : Addr) + 8 = 0x123fee0 by decide,idx]
  guard_step ip209f7b with [Form.test32,PrepMap.test32]
  refine GuardCert.jcc ip209f7d 0x209f90 0x209f7f (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    rfl
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]

theorem submitSqDirection (tx : Bool) (ip : x.pc = 0x209f90)
    (base : x.regs[14] = 0x123ff60) (bx : x.regs[3] = 0x123fed8) (ax : x.regs[0] = 0)
    (dir : memLoad x.ram 0x123ff64 8 = if tx then 0x20 else 0x40)
    (db : memLoad x.ram 0x123fee4 32 = if tx then 0x1040 else 0x1044) :
    GuardCert 3 x (SubmitRoute (if tx then 0x209f9a else 0x209fa5)
      (if tx then 0x1040 else 0x1044) x) := by
  apply GuardCert.atPc ip
  refine .issue ip209f90 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.regs[14]+4) 1
    rw [base]
    direct_guard []
  change GuardCert 2 ⟨0x209f95,x.regs,(cmpSpec (memLoad x.ram (x.regs[14]+4) 8) 0x20).store
    x.flags,x.ram⟩ _
  rw [base,show (0x123ff60 : Addr) + 4 = 0x123ff64 by decide,dir]
  change memLoad x.ram 0x123fee4#64 32 = _ at db
  guard_step ip209f95 with [bx,db]
  · direct_guard [bx]
  refine GuardCert.jcc ip209f98 0x209fa5 0x209f9a (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    cases tx <;> rfl
  · simp [ax]
  · simp
    cases tx <;> rfl
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.2]

theorem submitSq (tx : Bool) (ip : x.pc = 0x209f53)
    (base : x.regs[14] = 0x123ff60) (bx : x.regs[3] = 0x123fed8)
    (ax : x.regs[0].setWidth 32 ≠ 0)
    (cmd : SubmitInput (if tx then txSqBytes else rxSqBytes) x.ram)
    (reply : SqStack (if tx then 0x1040 else 0x1044) x.ram) :
    GuardCert 10 x (SubmitRoute (if tx then 0x209f9a else 0x209fa5)
      (if tx then 0x1040 else 0x1044) x) := by
  have op : memLoad x.ram 0x123ff62 8 = 1 := by
    rw [cmd.opcode]
    cases tx <;> rfl
  have dir : memLoad x.ram 0x123ff64 8 = if tx then 0x20 else 0x40 := by
    rw [cmd.direction]
    cases tx <;> rfl
  apply (submitDispatch ip base ax 1 op).bind (m := 6)
  intro y branch
  apply (submitSqIndex (x := y) branch.ip (by rw [branch.regs,bx])
    (by rw [branch.ram,reply.index])).bind (m := 3)
  intro z idx
  have regs : KeepsRegs [0,1] x.regs z.regs := by rw [← branch.regs]; exact idx.regs
  have ram := idx.ram.trans branch.ram
  apply (submitSqDirection (x := z) tx idx.ip
    ((regs 14 (by decide) (by decide)).trans base)
    ((regs 3 (by decide) (by decide)).trans bx) idx.ax (by rw [ram,dir])
    (by rw [ram,reply.offset])).weaken
  exact fun _ done => done.before regs ram

end Kernel.Proofs.Direct.FlowCert
