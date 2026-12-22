import Harness.Proofs.ProcessToolsCertifiedCover
import Harness.Proofs.ProcessToolsCertifiedRetTransport

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open Kernel.Proofs.Direct.UserAccess (canonical48)
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open Residual (stackTableRetSites)

private def retOperand : ToolOperand → Bool
  | .ret => true
  | _ => false

theorem retSite {i : Nat} (hi : i ∈ stackTableRetSites) :
    StackSite i .ret ∧ operandAt i = .ret := by
  have eq : stackTableRetSites.map (fun j => (j, StackOp.ret)) = ToolsTrace.retSites := by
    kernel_rfl
  have check : stackTableRetSites.all (fun j => retOperand (operandAt j)) = true := by
    kernel_rfl
  refine ⟨ToolsTrace.ret_site ?_, ?_⟩
  · rw [← eq]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  · have op := List.all_eq_true.mp check i hi
    cases h : operandAt i <;> simp [h, retOperand] at op ⊢

theorem retCertCanonical {i : Nat} (hi : i ∈ stackTableRetSites)
    (s : CPU) (access : Access i s) (phys : Bindings)
    (canonical : canonical48 (stackTop s) = true) :
    certifiedForm Slot3.profile phys (liveIn i).getLsbD s (rawAt i) (liveOut i).getLsbD := by
  letI : Bindings := Slot3.profile
  obtain ⟨site, op⟩ := retSite hi
  rw [Access, op] at access
  obtain ⟨bytes, _⟩ := access
  have read : DataReadable s (stackPtr s) 8 := AccessibleBytes.read bytes
  exact SlotTransportFor.certify (forms := Ret.canonicalForm) (out := (liveIn i).getLsbD)
    Ret.canonicalTransport ⟨site.raw, read, canonical, rfl⟩ site.keep

def Ret.noncanonicalForm {a : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu a live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  letI := guest
  a = ToolsShared.home ∧ live = ToolsShared.pages ∧ guest = Slot3.profile ∧
    ∃ i, i ∈ stackTableRetSites ∧ s.RIP = pcAt i ∧ Access i s ∧
      canonical48 (stackTop s) = false ∧ bytes = rawAt i ∧
      known = (liveIn i).getLsbD ∧ next = (liveOut i).getLsbD

theorem stackTableRetSites_cert_of (fault : SlotTransportFor Ret.noncanonicalForm)
    (i : Nat) (hi : i ∈ stackTableRetSites) : CertAt i := by
  intro phys s ip access
  cases can : canonical48 (stackTop s) with
  | true => exact retCertCanonical hi s access phys can
  | false =>
    exact SlotTransportFor.certify (forms := Ret.noncanonicalForm) (out := (liveOut i).getLsbD)
      fault ⟨rfl, rfl, rfl, i, hi, ip, access, can, rfl, rfl, rfl⟩ (fun _ h => h)

theorem stackTableRetSites_iff :
    (∀ i ∈ stackTableRetSites, CertAt i) ↔ SlotTransportFor Ret.noncanonicalForm := by
  refine ⟨?_, stackTableRetSites_cert_of⟩
  intro all guest w e sig b j p a live boot
  dsimp only
  intro s t bytes known next cov user step event irq clear root mapped ready agree form
    code gstep ready'
  obtain ⟨rfl, rfl, rfl, i, hi, ip, access, _, rfl, rfl, rfl⟩ := form
  exact certifiedTransport Slot3.profile w e sig b j p ToolsShared.home ToolsShared.pages boot
    s t (rawAt i) (liveIn i).getLsbD (liveOut i).getLsbD cov user step event irq clear
    root mapped ready agree (all i hi _ s ip access) code gstep ready'

theorem stackTableRetSites_cert (i : Nat) (hi : i ∈ stackTableRetSites) : CertAt i := by
  intro phys s _ access
  apply retCertCanonical hi s access phys
  obtain ⟨_, op⟩ := retSite hi
  rw [Access, op] at access
  obtain ⟨_, target⟩ := access
  have low : (stackTop s).toNat < 2^47 :=
    Nat.lt_trans target (by change Virtual.ceiling < 2^47; decide)
  exact Except.ok.inj ((Kernel.Proofs.Direct.UserAccess.position (stackTop s)).symm.trans
    ((Kernel.Proofs.Direct.RunNmi.canonical48 (stackTop s)).mpr (.inl low)))

theorem Ret.noncanonicalTransport : SlotTransportFor Ret.noncanonicalForm :=
  stackTableRetSites_iff.mp stackTableRetSites_cert

end JobChannel.HTTPS.Agent.ProcessTools.Certified
