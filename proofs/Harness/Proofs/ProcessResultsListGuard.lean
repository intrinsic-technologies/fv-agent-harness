import Harness.Proofs.ProcessResultsListGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Harness.Spec.Headline

variable {s t a p : CPU} {c : Region} {pc dest : Nat} {ret : Word}

theorem safeLocal (path : ToolsTrace.LocalPath c s t)
    (late : 0x1000019ce ≤ (pcAt c.base).toNat := by decide) : Safe s t := by
  induction path with
  | nil => exact .nil _
  | @cons s t u member step _ ih =>
    have lo := Nat.le_trans late member.1
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [eq] at lo
      exact (by decide : ¬ 0x1000019ce ≤ ToolIO.toolArgsReturnPC.toNat) lo
    · intro eq
      rw [eq] at lo
      exact (by decide : ¬ 0x1000019ce ≤ ToolIO.dispatchPC.toNat) lo

theorem safeCall (start : ToolsTrace.Cursor c s p pc)
    (call : ToolsTrace.Pushed p a dest ret) (body : Safe a t)
    (late : 0x1000019ce ≤ (pcAt c.base).toNat := by decide)
    (clear : pcAt pc ≠ ToolIO.toolArgsReturnPC ∧ pcAt pc ≠ ToolIO.dispatchPC := by decide) :
    Safe s t := by
  have off : ProcessTools.OffGate p := by rw [ProcessTools.OffGate,start.rip]; exact clear
  exact (safeLocal start.route late).join (.cons off call.trace body)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
