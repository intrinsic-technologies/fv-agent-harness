import Harness.Proofs.Guarantees.TlsJournalHelpers

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent (KernelRun)
open scoped JobChannel.Startup.Virtual

def TlsHelperCut (r : KernelRun) (t : Nat) : Prop :=
  serviceUser r t = true → TlsHelperPC (r.state t).cpu.RIP

end Harness.Proofs.ServiceObservable
