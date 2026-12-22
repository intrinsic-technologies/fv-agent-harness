import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot JobChannel.HTTPS.Agent

structure JournalSilent (r : KernelRun) (i : Nat) : Prop where
  post : serviceArrival r i ServiceSite.post = false
  write : serviceArrival r i SecureForeign.mbedtls_ssl_write.pc = false
  returned : serviceArrival r i ServiceSite.writeResume = false
  read : serviceArrival r i ServiceSite.readResume = false

def JournalQuiet (r : KernelRun) (i j : Nat) : Prop :=
  ∀ u, i ≤ u → u < j → JournalSilent r u

end Harness.Proofs.ServiceObservable
