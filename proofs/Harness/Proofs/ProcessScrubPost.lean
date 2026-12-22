import Harness.Proofs.ProcessScrubTrace
import Harness.Proofs.ServiceObservable
import Harness.Proofs.AppWalkPost

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport (Boundary)
open JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk (PostBack)
open Kernel.Spec.Guarantees.ProcessView (User)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j t : Nat} {s u : Slot.CPU} {raw : JobChannel.Bytes}

theorem Scratch.ofPostBack (back : PostBack s u raw) (arena : Secure.ZeroArena s.external) :
    Scratch u :=
  ⟨back.input,back.line,back.arena arena⟩

theorem Completed.ofPostBack (ij : i < j) (jt : j < t) (entry : Boundary r (i+1) s)
    (source : User r.state j 0) (after : Boundary r (j+1) u)
    (back : PostBack s u raw) (arena : Secure.ZeroArena s.external) :
    Completed r i t := by
  refine ⟨j,ij,jt,ServiceObservable.arrival_iff.mpr ?_,s,u,entry.projection,
    after.projection,back.erased,Scratch.ofPostBack back arena⟩
  exact ⟨ServiceObservable.serviceUser_iff.mpr source,
    ServiceObservable.serviceUser_iff.mpr after.user,after.rip.trans back.rip⟩

end Harness.Proofs.ProcessScrub
