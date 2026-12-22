import Kernel.Proofs.ProcessRunKillVictimCall
import Kernel.Proofs.PrepMsrKillStack

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem spill_killStack (y : View) : Kill.spill y = killStack y.regs y.ram := by
  unfold Kill.spill Kernel.Proofs.Direct.UserCopy.saved killStack
  first
    | rfl
    | simp only [BitVec.reduceAdd]

theorem victim_handler {y : View} (pc : y.pc = 0x201d80) (sp : y.regs[4] = 0x123ff18)
    (nine : y.regs[2] = 9) (good : ¬ BadPid y.regs[6])
    (caller : Inside Direct.Inputs (y.regs[7] + 0x2b4) 4) {t : Nat}
    (vt : Victim (killStack y.regs y.ram) (y.regs[6].setWidth 32) y.regs[7] y.regs[2] t) :
    SysTransition.History.Safe.Proof
      (11 + (2 + (4 + (loopCost (killStack y.regs y.ram) (y.regs[6].setWidth 32) 16 0 +
        outCost (fun _ => 12) (killStack y.regs y.ram) (y.regs[6].setWidth 32) 16 0))))
      y (fun w => ∃ base, ScanBase y.regs base ∧ VictimCall base (killStack y.regs y.ram) t w) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.bind (kill_enter _ _ _ sp) ?_
  rintro w ⟨wpc,_,hs⟩
  refine AvoidCert.bind (kill_start9 wpc hs nine) fun z hz => ?_
  exact scanVictimFrom hz good caller vt

end Kernel.Proofs.Direct.SlotModel.ProcessKill
