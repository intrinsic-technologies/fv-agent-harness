import Harness.Proofs.OfflineBoot
import Harness.Proofs.Headline.ProcessWireJoinForms
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.ProcessServiceCallsAssemblySpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Headline

open Harness.Spec.Headline
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch (ServiceStartup)

theorem offlineAtCutsOfPaths (viewAt : ServiceTrace.ViewAtTlsCut)
    (startup : ServiceStartup) (sites : ServiceForms)
    (cold : ColdGuest) (boot : HighMain.BootClock) (token : HighMain.TokenReturn)
    (calls : HighSys.BoundaryCalls) (move : HighSys.Move) (args : HighMain.PortRequest)
    (dispatch : HighMain.ReadDispatch) (stopped : HighMain.ReadStopped)
    (clock : HighMain.RequestClock) (reject : HighMain.RejectStart)
    (invalid : HighMain.InvalidStart) (back : HighMain.FailureBack)
    (leave : HighMain.Leave) : OfflineAtCuts := by
  apply Offline.ofSilent pinned
  intro r ed images k t cov eq lt first absent
  subst k
  have cut : Horizon r (userStart r t) t := ⟨pinned,cov,rfl⟩
  have tls : TlsLibraryContractAt r t := by
    intro j start _ present
    rw [start.unique first] at present
    exact (present absent).elim
  have view := viewAt images cov first tls
  exact JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline.silence
    ⟨cut,first,view,sites cut view,calls,move,args⟩
    ⟨⟨reject,invalid,back,leave⟩,dispatch,stopped,clock⟩
    cold boot token (Nat.le_of_lt lt) (startup images.1 first) absent

end Harness.Proofs.Headline
