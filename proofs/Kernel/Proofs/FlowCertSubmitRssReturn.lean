import Kernel.Proofs.FlowCertSubmitDispatch
import X86Proofs.Program.Compose

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

theorem rssResultByte (a : Addr) (af : Bool) :
    (mergeGPR 8 (setccSpec (condHolds 5 (testSpec af (a.setWidth 32) (a.setWidth 32)))) a).setWidth 8 =
      if a.setWidth 32 = 0 then 0 else 1 := by
  rw [setWidth_mergeGPR8]
  change setccSpec (!((a.setWidth 32 &&& a.setWidth 32) == 0)) = _
  rw [BitVec.and_self]
  simp [setccSpec]

theorem submitRssReturn {x : View} {r : Regs} {ret : Addr} (ip : x.pc = 0x20a044)
    (sp : x.regs[4] = 0x123fdf0) (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 9 x (SubmitExit r ret (if x.regs[0].setWidth 32 = 0 then 0 else 1) x) := by
  apply GuardCert.atPc ip
  refine .issue ip20a044 rfl trivial (fun _ => .nil) (fun q => ?_)
  let flags := testSpec (oracleBit q.oracle) (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)
  change GuardCert 8 ⟨0x20a046,x.regs,flags.store x.flags,x.ram⟩ _
  refine .issue ip20a046 rfl trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert 7 ⟨0x20a049,
    x.put 0 (mergeGPR 8 (setccSpec (condHolds 5 (StatusFlags.ofRFLAGS (flags.store x.flags))))
      x.regs[0]),flags.store x.flags,x.ram⟩ _
  rw [StatusFlags.ofRFLAGS_store]
  refine submitJump ip20a049 0x209f81 (by decide +kernel) (by decide) rfl ?_
  have convert : (if x.regs[0].setWidth 32 = 0 then 0 else 1 : Addr) =
      (if x.regs[0].setWidth 32 = 0 then 0 else 1 : BitVec 8).setWidth 64 := by split <;> rfl
  rw [convert]
  refine submitExitFrom saved low ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [View.put,sp]
  · simp only [View.put,Vector.getElem_set]
    exact rssResultByte _ _
  · intro j hj ne
    simp at ne
    simp [View.put,Ne.symm ne.1]
  · rfl

end Kernel.Proofs.Direct.FlowCert
