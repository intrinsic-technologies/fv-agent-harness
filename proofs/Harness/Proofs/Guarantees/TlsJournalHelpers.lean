import Harness.Proofs.Guarantees.TlsJournalSpec
import Harness.Proofs.ProcessTransportCursorVisit

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent (KernelRun)
open JobChannel.HTTPS.Agent.ServiceElf.Transport (InLibrary CallbackSite ViewAt)
open Kernel.Spec.Guarantees (FirstUser)
open Kernel.Spec.Guarantees.ProcessView (Next)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual

def TlsHelperPC (pc : BitVec 64) : Prop :=
  CallbackSite pc ∧ pc ≠ pcAt ServiceSite.post ∧
    pc ≠ pcAt SecureForeign.mbedtls_ssl_write.pc

end Harness.Proofs.ServiceObservable
