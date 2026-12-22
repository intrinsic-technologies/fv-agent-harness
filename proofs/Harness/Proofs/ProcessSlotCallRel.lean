import Harness.Proofs.ProcessSlotStore
import Harness.Proofs.ProcessSlotCallBridge
import Kernel.Proofs.BusCallRel

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem callRelStepOfStore (slotSpan : SlotSpan) (storeStep : StoreStep) : CallRelStep := by
  intro home live guest w e sig b j p s t known disp boot cov user step event clear root mapped
    ready agree code low pre gstep
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  have hc := codeIn_guest code
  have run := call_rel32_step s gready disp hc.bytesAt
    (hc.below (by simp [encodeCallRel32]) (by simp [encodeCallRel32])) low pre.write
  refine stepOfCall slotSpan storeStep false 5 (branchTarget s.RIP 5 (disp.signExtend 64))
    ?_ run boot cov user step event clear root mapped agree code low pre gstep
  rw [rb.rip]
  exact Kernel.Proofs.Direct.UserStepBus.call_rel32 (inst := bindAt e x) _ _ _

theorem callRelStep : CallRelStep := callRelStepOfStore slotSpan storeStep

end Harness.Proofs.ProcessSlotTransport
