import Harness.Proofs.ProcessResultsReadEnd
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open ProcessTools (OffGate)
open ToolsEffects (body1d87 body1e7f)
open ResultIO (formatted)

abbrev Guard := ProcessTools.Path OffGate

variable {s t : CPU} {c : Region}

theorem guardLocal (h : ToolsTrace.LocalPath c s t)
    (bounds : ToolIO.dispatchPC.toNat < (pcAt c.base).toNat ∨
      (pcAt c.base).toNat + c.bytes.length ≤ ToolIO.toolArgsReturnPC.toNat := by decide) :
    Guard s t := by
  have lt : ToolIO.toolArgsReturnPC.toNat < ToolIO.dispatchPC.toNat := by decide
  induction h with
  | nil => exact .nil _
  | cons mem step _ ih =>
    refine .cons ?_ step ih
    unfold Member at mem
    constructor <;> intro eq <;> rw [eq] at mem <;> omega

theorem fromGuard (h : Guard s t) : Route s t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

structure GuardedErrors : Prop where
  denied : ∀ {a s}, Path a s → Binary.Site body1d87 s 0x1d9c →
    PartialReply s [] → gpr s 15 = 0 → (gpr s 0).toInt < 0 →
    ∃ t, Guard s t ∧ Output s t (formatted a (.failed .openFile (gpr s 0).toInt))
  failed : ∀ {a s}, Path a s → Binary.Site body1d87 s 0x1dca → Descriptor s →
    ∃ t, Guard s t ∧ Output s t (formatted a (.failed .read (gpr s 13).toInt))

theorem GuardedErrors.forget (h : GuardedErrors) : Errors := by
  constructor
  · intro a s p site buf zero neg
    obtain ⟨t,g,out⟩ := h.denied p site buf zero neg
    exact ⟨t,fromGuard g,out⟩
  · intro a s p site buf
    obtain ⟨t,g,out⟩ := h.failed p site buf
    exact ⟨t,fromGuard g,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
