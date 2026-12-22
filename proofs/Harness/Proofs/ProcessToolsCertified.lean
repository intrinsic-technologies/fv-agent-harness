import Harness.Proofs.ProcessToolsOrdinary
import Harness.Proofs.ProcessSlotFamily

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def CertAt (i : Nat) : Prop :=
  ∀ (phys : Bindings) (s : CPU), s.RIP = pcAt i → Access i s →
    certifiedForm Slot3.profile phys (liveIn i).getLsbD s (rawAt i) (liveOut i).getLsbD

theorem formsTransport : SlotTransportFor certifiedForm := certifiedTransport

theorem siteForms (all : ∀ i, ordinaryAt i = true → CertAt i) : SiteForms certifiedForm := by
  intro phys i ok s ip access
  exact ⟨_, all i ok phys s ip access, fun _ bit => bit⟩

theorem CertAt.of {forms : FormFamily} {i : Nat} (proof : SlotTransportFor forms)
    (site : ∀ (phys : Bindings) (s : CPU), s.RIP = pcAt i → Access i s →
      ∃ out, forms Slot3.profile phys (liveIn i).getLsbD s (rawAt i) out ∧
        ∀ b, (liveOut i).getLsbD b = true → out b = true) :
    CertAt i := by
  intro phys s ip access
  obtain ⟨out, form, keep⟩ := site phys s ip access
  exact SlotTransportFor.certify proof form keep

theorem siteForms_of_covered (covered : List Nat) (cert : ∀ i, i ∈ covered → CertAt i)
    (rest : ∀ i, ordinaryAt i = true → i ∉ covered → CertAt i) :
    SiteForms certifiedForm :=
  siteForms fun i ok => if h : i ∈ covered then cert i h else rest i ok h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
