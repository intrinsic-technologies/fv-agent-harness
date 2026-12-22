import Harness.Proofs.ResultErrorGuardSpec
import Harness.Proofs.ResultErrorCode

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open ProcessTools (OffGate)

variable {s t : CPU} {pc : Nat}

abbrev Safe := ProcessTools.Path OffGate
abbrev Away (pc : Nat) : Prop :=
  pcAt pc ≠ ToolIO.toolArgsReturnPC ∧ pcAt pc ≠ ToolIO.dispatchPC

theorem offAt (ip : s.RIP = pcAt pc) (free : Away pc := by unfold Away; decide) : OffGate s := by
  unfold OffGate
  rw [ip]
  exact free

theorem routeOf (h : Safe s t) : Route s t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem namePath (h : ToolsTrace.LocalPath nameCode s t) : Safe s t := by
  induction h with
  | nil => exact .nil _
  | @cons a b c loc step _ ih =>
    refine .cons ?_ step ih
    have lt := loc.2
    constructor
    · intro eq
      rw [eq] at lt
      exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat <
        (pcAt nameCode.base).toNat + nameCode.bytes.length) lt
    · intro eq
      rw [eq] at lt
      exact (by decide : ¬ ToolIO.dispatchPC.toNat <
        (pcAt nameCode.base).toNat + nameCode.bytes.length) lt

theorem callPath (h : ToolsTrace.LocalPath callCode s t) : Safe s t := by
  induction h with
  | nil => exact .nil _
  | @cons a b c loc step _ ih =>
    refine .cons ?_ step ih
    have le := loc.1
    constructor
    · intro eq
      rw [eq] at le
      exact (by decide : ¬ (pcAt callCode.base).toNat ≤ ToolIO.toolArgsReturnPC.toNat) le
    · intro eq
      rw [eq] at le
      exact (by decide : ¬ (pcAt callCode.base).toNat ≤ ToolIO.dispatchPC.toNat) le

end JobChannel.HTTPS.Agent.ProcessResults.Err
