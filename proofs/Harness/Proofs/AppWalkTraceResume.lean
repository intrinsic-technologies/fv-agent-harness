import Harness.Proofs.AppWalkProtected
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough Scratch)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem traceResume (execute : ProtectedThrough) (reject : ServiceTrace.Rejected) :
    ServiceTrace.Resume := by
  intro r k t i z y root caller s u loop wire raw run live rest call back
  obtain ⟨_,here,_,_⟩ := resumeFrame call back.toPostBack
  obtain ⟨v,path,walk,regs⟩ := protectedTest here
  apply ServiceTrace.regularBind (execute run.horizon run.view run.forms walk live.lo
    live.hi live.here (fun {_} dest => TlsEntrySp.Observation.offset dest path.ip
      (by split <;> decide)))
  intro l lo hi steps last
  have scratch : Scratch v := by
    unfold Scratch
    rw [path.mem]
    exact live.scratch
  have next := live.transport lo hi steps last scratch
  have result := resumeResult call back.toPostBack path.forget regs
  split at result
  · exact (reject run next result).finish
  · rename_i valid
    exact .inr ⟨l,Nat.le_refl _,hi,fun _ a b => False.elim (by omega),
      v,next,restingAfter rest back valid path.mem,result,valid⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
