import Harness.Proofs.ProcessResultsStatGuardSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline

variable {c : Region} {s t : CPU}

theorem guardedLocal (p : ToolsTrace.LocalPath c s t)
    (apart : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018d9 ∨
      0x1000018e1 < (pcAt c.base).toNat := by decide) :
    ProcessTools.Path ProcessTools.OffGate s t := by
  induction p with
  | nil => exact .nil _
  | @cons s t u m step _ ih =>
    refine .cons ?_ step ih
    unfold Member at m
    constructor
    · intro hit
      rw [hit] at m
      have eq : ToolIO.toolArgsReturnPC.toNat = 0x1000018d9 := rfl
      omega
    · intro hit
      rw [hit] at m
      have eq : ToolIO.dispatchPC.toNat = 0x1000018e1 := rfl
      omega

theorem forgetGuard (h : ProcessTools.Path ProcessTools.OffGate s t) : Route s t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem unguard (h : GuardedFormat) : Format := by
  intro r k a e s t f tag entry ret
  obtain ⟨u,o,p,inv,out⟩ := h tag entry ret
  exact ⟨u,o,forgetGuard p,inv,out⟩

theorem unguardFailure {pc : Nat} {d : Reg} (h : GuardedTail pc d) : FailureTail pc d := by
  intro s name path v site buf room low msg value data clean len
  obtain ⟨u,p,out⟩ := h (name := name) (v := v) site buf room low msg value data clean len
  exact ⟨u,forgetGuard p,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.Stat
