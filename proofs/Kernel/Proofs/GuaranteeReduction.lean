import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Resume
import Kernel.Proofs.CheckedClaims
import Kernel.Proofs.Consequences
import Kernel.Proofs.ConsolePolicy
import Kernel.Proofs.InterruptProfile
import Kernel.Proofs.ResumeReturns
import Kernel.Proofs.RunIngressIsolation
import Kernel.Proofs.RunSecurityConfinement

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.GuaranteeReduction

open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {I G : Invariant} {J : RunIngress.Strengthening}

theorem mapped (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation) :
    RunSecurity.LiveSlot I userMappingsConfined := by
  intro w e sig b k c h user
  have step := ((net sig).2 w e b h.boot).2.2 k h.covered
  have here := h.state
  subst c
  obtain ⟨i,active,_,confined,_⟩ := (step.2.2.2.2.2.1 user).1
  exact ⟨i,active,confined⟩

def PrivilegedIO (I : Invariant) : Prop :=
  ∀ {w e sig b k c d o}, RunSecurity.At I w e sig b k c →
    c.cpu.CPL ≠ 3 → Edge e sig k c d o →
    NoPortIo o ∧ (∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i →
      i.val ≠ 0 → o.mmioWrites = [])

theorem network (run : InductiveRun I) (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation)
    (io : PrivilegedIO I) : Kernel.Proofs.Checked.NetworkEgressContainment pin := by
  intro w e sig b hb k cov
  have allowed := Tx_allowed (transport_authority net w e sig b hb k cov)
  have quiet := ring3_quiet net hb cov
  by_cases user : (traceWith e sig b k).cpu.CPL = 3
  · have q := quiet user
    exact ⟨allowed,⟨q.1,q.2.1⟩,quiet,fun _ _ _ => q⟩
  · have edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
        (obsWith e sig b k) := next_actual (next_of_coverage (run.safe.boundary hb sig) k cov)
    obtain ⟨ports,bar⟩ := io (RunSecurity.atTrace run hb (cov.mono (Nat.le_succ k))) user edge
    exact ⟨allowed,ports,quiet,fun i active nz => ⟨ports.1,ports.2,bar i active nz⟩⟩

theorem containment (run : InductiveRun I) (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation)
    (io : PrivilegedIO I) : Kernel.Proofs.Checked.selectedEgressContainment := by
  exact ⟨network run net io,transport_authority net,run.footprint⟩

theorem memory (run : InductiveRun I) (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation)
    (ring : RunSecurity.RingRule I userMappingsConfined awsInterruptProfile)
    (progress : Kernel.Proofs.Checked.FiniteNmiProgress pin) : Kernel.Proofs.Checked.selectedMemoryConfinement := by
  obtain ⟨writes,reads⟩ := RunSecurity.confinement run (mapped net) ring
  obtain ⟨safe,noHang⟩ := quiet_progress progress run.safe
  exact ⟨writes,reads,run.image,safe,noHang,run.mask,run.payload⟩

theorem ingress (run : InductiveRun I) (out : Kernel.Proofs.Checked.selectedEgressContainment)
    (progress : Kernel.Proofs.Checked.FiniteNmiProgress pin) (ret : Resume.LocalReturns I)
    (paired : RunIngress.Local I J) :
    Kernel.Proofs.Checked.selectedIngressRobustness ∧ Kernel.Proofs.Checked.selectedIngressIsolation := by
  have iso := RunIngress.isolation run paired
  have returns := Resume.nmiReturns run ret
  exact ⟨⟨⟨profile_ok,run.safe,out.networkEgress,out.transmitAuthority,
    run.mask,stack_of_return returns,returns,progress⟩,ingress_outputs iso⟩,iso⟩

theorem guarantees (run : InductiveRun I) (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation)
    (io : PrivilegedIO I)
    (ring : RunSecurity.RingRule I userMappingsConfined awsInterruptProfile)
    (progress : Kernel.Proofs.Checked.FiniteNmiProgress pin) (ret : Resume.LocalReturns I)
    (paired : RunIngress.Local I J) (mac : Kernel.Proofs.Checked.selectedMacAdoption)
    (console : Console.Rule pin Kernel.Proofs.selectedDestination G)
    (key : Kernel.Proofs.Checked.selectedStartupPageConfinement) (prep : Kernel.Proofs.Checked.GrubBoot.Preparation pin) :
    Kernel.Proofs.Checked.Results := by
  have out := containment run net io
  have hi := ingress run out progress ret paired
  exact ⟨out,memory run net ring progress,hi.1,hi.2,net,⟨selectedImage,prep⟩,mac,key,console.consolePolicy⟩

end Kernel.Proofs.Direct.GuaranteeReduction
