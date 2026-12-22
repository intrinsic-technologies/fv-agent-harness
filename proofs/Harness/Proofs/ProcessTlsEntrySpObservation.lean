import Harness.Proofs.ProcessTlsEntrySpSpec
import Harness.Proofs.ProcessOfferStackEntrySpec
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ProcessTransportAppEntryPrefix
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open scoped JobChannel.Startup.Virtual

structure Evidence (r : KernelRun) (k i : Nat) (f : SecureForeign) : Prop where
  call : Call r i
  bank : QueueProof.ApplicationBank f (slotCpu r (i+1))
  arena : ArenaRequired r k i f
  setup : f = .mbedtls_ssl_setup → AppEntry.SetupPrefix r k i
  post : (PostAllowed f ∨ f = .mbedtls_ssl_free) → PostHistory r k i
  setter : f = .mbedtls_ssl_set_hostname → PostBeforeHost r k i
  free : f = .mbedtls_ssl_free → (slotCpu r i).RIP = pcAt 0x1887

def Observation (r : KernelRun) (i : Nat) : Prop :=
  ∀ {k j f}, InLibrary r k i j f → Evidence r k i f

end JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
