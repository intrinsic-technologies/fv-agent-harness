import Harness.Proofs.ProcessAppSendRegularSpec
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open _root_.Harness.Proofs.ProcessScrub (ServiceThrough)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem OrdinaryTarget.protect {u : Slot.CPU} (h : OrdinaryTarget u.RIP) :
    ProtectedTarget u :=
  ⟨h.1.1,h.2.1,fun eq => (h.2.2.1 eq).elim⟩

theorem regularPath (one : ServiceThrough) : RegularPath := by
  intro r k i t s u run ki it here low path
  induction path generalizing i with
  | nil => exact .inr ⟨i,Nat.le_refl _,it,.empty,here⟩
  | cons edge mem dest _ ih =>
    apply (one run.horizon run.view run.forms edge (OrdinaryTarget.protect dest)
      (.still mem) low ki it here (fun b => TlsEntrySp.Observation.low b dest.2.2.2)).bind
    rintro m le mt _ ⟨_,next⟩
    exact ih (Nat.le_trans ki le) mt next dest.2.2.2

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
