import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotReadAlu

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def aluMemSub : List Nat :=
  [0xe34]

theorem aluMemSub_cert (i : Nat) (h : i ∈ aluMemSub) : CertAt i := by
  have idx : i = 0xe34 := by simpa only [aluMemSub, List.mem_singleton] using h
  subst i
  have raw : rawAt 0xe34 = [0x48, 0x2b, 0x0f] := by kernel_rfl
  have op : operandAt 0xe34 = .data (.base 7 .none) 3 8 := by kernel_rfl
  have flags : liveOut 0xe34 = 0 := by kernel_rfl
  apply CertAt.of (forms := ReadAlu.Form) ReadAlu.transport
  intro _ s ip access
  rw [Access, op] at access
  letI : Bindings := Slot3.profile
  rw [raw]
  refine ⟨fun _ => false, ⟨(.base 7 .none), 3, 8, _,
    .sub_r64_m64 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide), ?_, ?_⟩, ?_⟩
  · refine DataLoadPre.mk (s := s) (len := 8)
      (addr := fun u => (AddrMode.base 7 .none).addr u (offsetBy s.RIP 3)) rfl ?_
    rw [ip]
    exact AccessibleBytes.read access
  · intro _ bit
    contradiction
  · simp [flags]

end JobChannel.HTTPS.Agent.ProcessTools.Certified
