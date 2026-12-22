import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86Proofs

@[instance_reducible] def SiteScope.beforePage : SiteScope where
  allowed i := if i = 0x49b8 then False else True
  ack := by
    intro i h
    unfold AckSite at h
    rw [ite_eq_right (by omega)]
    trivial

abbrev BeforePage {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (s u : X86.State σ) : Prop :=
  letI := SiteScope.beforePage
  CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
