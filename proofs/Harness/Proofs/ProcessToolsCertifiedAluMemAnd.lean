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

def aluMemAnd : List Nat :=
  [0x1b6f]

theorem aluMemAnd_cert (i : Nat) (h : i ∈ aluMemAnd) : CertAt i := by
  have idx : i = 0x1b6f := by simpa only [aluMemAnd, List.mem_singleton] using h
  subst i
  have raw : rawAt 0x1b6f = [0x23, 0x45, 0x90] := by kernel_rfl
  have op : operandAt 0x1b6f = .data (.base 5 (.d8 0x90)) 3 4 := by kernel_rfl
  have flags : liveOut 0x1b6f = 0 := by kernel_rfl
  apply CertAt.of (forms := ReadAlu.Form) ReadAlu.transport
  intro _ s ip access
  rw [Access, op] at access
  letI : Bindings := Slot3.profile
  rw [raw]
  refine ⟨fun _ => false, ⟨(.base 5 (.d8 0x90)), 3, 4, _,
    .and_r32_m32 0 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide), ?_, ?_⟩, ?_⟩
  · refine DataLoadPre.mk (s := s) (len := 4)
      (addr := fun u => (AddrMode.base 5 (.d8 0x90)).addr u (offsetBy s.RIP 3)) rfl ?_
    rw [ip]
    exact AccessibleBytes.read access
  · intro _ bit
    contradiction
  · simp [flags]

end JobChannel.HTTPS.Agent.ProcessTools.Certified
