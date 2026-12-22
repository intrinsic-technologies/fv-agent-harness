import Harness.Proofs.ProcessTransportPollTraceWalk
import Harness.Proofs.ProcessTransportPollTraceReceive
import Harness.Proofs.ProcessTransportPollProtectedReceive
import Harness.Proofs.ProcessTransportPollProtectedRxReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t d j count : Nat} {root s u : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

theorem Replay.receive (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (frame : Launch.Machine.Frame s 0x785 (d+2) vs)
    (state : Iteration s count) (room : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat)
    (upper : (stackPtr s).toNat ≤ (stackPtr root).toNat) :
    Guarded r k i t (stackPtr root).toNat fun l =>
      i < l ∧ ∃ a b u, Boundary r l u ∧ RxIssue s a d vs ∧
        RxBack (physicalEnv r k t) s a b u (d+2) vs ∧ Iteration u count := by
  obtain ⟨a,path,issue⟩ := protectedRxIssue stablePush frame state room
  refine Guarded.bind (e.follow ki it before (path.mono upper)
    (by rw [frame.rip]; decide) (by rw [issue.frame.rip]; decide)) ?_
  intro j ij jt _ atCall
  refine Guarded.bind (issue.trace (top := (stackPtr root).toNat) e.run (Nat.le_trans ki ij) jt atCall
    (Nat.le_trans (by decide : Global.rxf.toNat + 2048 ≤ Launch.Machine.srcEnd + 280) e.room)) ?_
  rintro l jl lt _ ⟨strict,b,atReply,edge,ready,ip,sp,kept,delta⟩
  obtain ⟨u,rest,back⟩ := issue.protectedResume (env := physicalEnv r k t) frame edge ready ip sp kept delta
  rcases e.follow (by omega) lt atReply (rest.mono (Nat.zero_le _)) (by rw [ip]; decide)
      (by rw [back.frame.rip]; decide) with cut | ⟨m,lm,mt,steps,clean,above,last⟩
  · exact .inl cut
  exact .inr ⟨m,lm,mt,steps,clean,above,by omega,a,b,u,last,issue,back,state.kept back.saved⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
