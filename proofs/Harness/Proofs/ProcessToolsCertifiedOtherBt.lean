import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegLogic

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def otherBt : List Nat :=
  [0xb86]

theorem otherBt_cert (i : Nat) (h : i ∈ otherBt) : CertAt i := by
  have idx : i = 0xb86 := by simpa only [otherBt, List.mem_singleton] using h
  subst i
  have raw : rawAt 0xb86 = [0x49, 0x0f, 0xa3, 0xcf] := by kernel_rfl
  have mask : liveOut 0xb86 = BitVec.twoPow 64 0 := by kernel_rfl
  apply CertAt.of (forms := regLogicForm) regLogicTransport
  intro _ s _ _
  let out := btKnown (liveIn 0xb86).getLsbD
  refine ⟨out, ⟨out, ?_, fun _ bit => bit⟩, ?_⟩
  · rw [raw]
    exact .bt_r64_r64 0x49 (by decide) 0xcf (by decide)
  · intro b bit
    rw [mask] at bit
    simp [BitVec.getLsbD_twoPow] at bit
    have eq : b = 0 := by omega
    subst b
    rfl

end JobChannel.HTTPS.Agent.ProcessTools.Certified
