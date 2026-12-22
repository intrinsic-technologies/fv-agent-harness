import Kernel.Proofs.FlowCertSubmitSq

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

variable {x : View} {r : Regs} {ret : Addr}

theorem submitTxCheck (ip : x.pc = 0x209f9a) (sp : x.regs[4] = 0x123fdf0)
    (ax : x.regs[0] = 0) (cx : x.regs[1] = 0x1040)
    (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 9 x (SubmitExit r ret 1 x) := by
  apply GuardCert.atPc ip
  refine .issue ip209f9a rfl trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert 8 ⟨0x209fa0,x.regs,(cmpSpec (x.regs[1].setWidth 32) 0x1040).store
    x.flags,x.ram⟩ _
  rw [cx]
  guard_step ip209fa0 with [Form.setByte,PrepCert.Form.setByte,PrepParams.byteWrite,
    StatusFlags.ofRFLAGS_store,ax]
  refine submitJump ip209fa3 0x209f81 (by decide +kernel) (by decide) rfl ?_
  refine submitExitFrom (al := 1) saved low ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [sp]
  · simp only [Vector.getElem_set,ite_true]
    rfl
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]
  · rfl

theorem submitRxCheck (ip : x.pc = 0x209fa5) (ax : x.regs[0] = 0) (cx : x.regs[1] = 0x1044) :
    GuardCert 4 x (SubmitRoute 0x209fb0 0 x) := by
  apply GuardCert.atPc ip
  refine .issue ip209fa5 rfl trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert 3 ⟨0x209fab,x.regs,(cmpSpec (x.regs[1].setWidth 32) 0x1044).store
    x.flags,x.ram⟩ _
  rw [cx]
  refine GuardCert.jcc ip209fab 0x209f7f 0x209fad (by decide +kernel)
    (by decide) (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  guard_step ip209fad with []
  guard_step ip209faf with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [ax]
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.2]

theorem submitTxSq (ip : x.pc = 0x209f53) (sp : x.regs[4] = 0x123fdf0)
    (base : x.regs[14] = 0x123ff60) (bx : x.regs[3] = 0x123fed8)
    (ax : x.regs[0].setWidth 32 ≠ 0) (cmd : SubmitInput txSqBytes x.ram)
    (reply : SqStack 0x1040 x.ram) (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 19 x (SubmitExit r ret 1 x) := by
  apply (submitSq true ip base bx ax cmd reply).bind (m := 9)
  intro y route
  apply (submitTxCheck (x := y) route.ip ((route.regs 4 (by decide) (by decide)).trans sp)
    route.ax route.count (route.ram.symm ▸ saved) low).weaken
  intro z done
  exact done.before (route.regs.mono (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp)) route.ram

theorem submitRxSq (ip : x.pc = 0x209f53)
    (base : x.regs[14] = 0x123ff60) (bx : x.regs[3] = 0x123fed8)
    (ax : x.regs[0].setWidth 32 ≠ 0) (cmd : SubmitInput rxSqBytes x.ram)
    (reply : SqStack 0x1044 x.ram) : GuardCert 14 x (SubmitRoute 0x209fb0 0 x) := by
  apply (submitSq false ip base bx ax cmd reply).bind (m := 4)
  intro y route
  apply (submitRxCheck (x := y) route.ip route.ax route.count).weaken
  exact fun _ done => done.before route.regs route.ram

end Kernel.Proofs.Direct.FlowCert
