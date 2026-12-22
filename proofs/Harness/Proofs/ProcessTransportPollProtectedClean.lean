import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
attribute [local instance] SiteScope.noFill
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t : X86.State σ} {i : Nat}

theorem ProtectedPath.pollPath (h : ProtectedPath (zone := SiteScope.noFill) s t i) :
    CertPath (zone := SiteScope.all) s t i :=
  CertPath.mk (zone := SiteScope.all) h.toAt (CleanProtectedWalk.forgetWalk h.walk) h.mem

end JobChannel.HTTPS.Agent.ServiceElf.Transport
