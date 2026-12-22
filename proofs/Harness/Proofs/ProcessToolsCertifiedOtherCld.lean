import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotMisc

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def otherCld : List Nat :=
  [0x0]

theorem otherCld_cert (i : Nat) (h : i ∈ otherCld) : CertAt i := by
  have idx : i = 0 := by simpa only [otherCld, List.mem_singleton] using h
  subst i
  have bytes : rawAt 0 = [0xfc] := by kernel_rfl
  have flags : Enough (liveIn 0) (liveOut 0) := by unfold Enough; kernel_rfl
  have enc : MiscEncoding (rawAt 0) := by rw [bytes]; exact .cld
  exact CertAt.of (forms := miscForm) miscTransport fun _ _ _ _ =>
    ⟨(liveIn 0).getLsbD, ⟨enc, fun _ bit => bit⟩, fun _ bit => flags.bit bit⟩

end JobChannel.HTTPS.Agent.ProcessTools.Certified
