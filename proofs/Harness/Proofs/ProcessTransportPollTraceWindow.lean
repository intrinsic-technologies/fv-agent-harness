import Harness.Proofs.ProcessTransportPollTraceWalk
import Harness.Proofs.ProcessTransportPollProtectedAckCall
import Harness.Proofs.ProcessTransportPollProtectedAckSetup
import Harness.Proofs.ProcessTransportPollProtectedReload
import Harness.Proofs.ProcessTransportPollLinkedAck

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t d j count : Nat} {root s u : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

theorem Replay.ack (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (frame : Launch.Machine.Frame s 0x9e4 (d+10) vs)
    (access : GlobalAccess s) (sock : SocketAt s z) (online : z.phase = .online)
    (reach : Reach cfg z) (ack : UInt32) (arg : dword s 7 = ack.toBitVec)
    (room : Launch.Machine.srcEnd + 80 ≤ (stackPtr s).toNat)
    (upper : (stackPtr s).toNat ≤ (stackPtr root).toNat) :
    Guarded r k i t (stackPtr root).toNat fun l =>
      ∃ u, Boundary r l u ∧ AfterAck s (d+10) vs cfg (onAck z ack) u := by
  have route := pollAckCall stablePush (physicalEnv r k t) frame access sock online reach ack arg room
  have first : s.RIP ≠ pcAt 0x1a82 := by rw [frame.rip]; decide
  rcases route with ⟨v,path,post⟩ | ⟨x,y,a,path,call,low,le,cont⟩
  · rcases e.follow ki it before (path.mono upper) first (by rw [post.frame.rip]; decide) with
        cut | ⟨l,il,lt,steps,clean,above,last⟩
    · exact .inl cut
    exact .inr ⟨l,il,lt,steps,clean,above,v,last,post⟩
  refine Guarded.bind
    (e.follow ki it before (path.mono upper) first (by rw [call.request.pos.ip]; decide)) ?_
  intro j ij jt _ atClock
  refine Guarded.bind (e.clock call low (Nat.le_trans le upper) (Nat.le_trans ki ij) jt atClock) ?_
  rintro l jl lt _ ⟨_,b,value,atReply,edge,response⟩
  obtain ⟨v,rest,post⟩ := cont b value edge response
  rcases e.follow (by omega) lt atReply (rest.mono upper) (by rw [response.ip]; decide)
      (by rw [post.frame.rip]; decide) with cut | ⟨m,lm,mt,steps,clean,above,last⟩
  · exact .inl cut
  exact .inr ⟨m,lm,mt,steps,clean,above,v,last,post⟩

theorem Replay.retire (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (reach : Reach cfg z)
    (here : Here root s 0x9c8 (d+10) vs) (access : GlobalAccess s) (route : SendRoute s cfg)
    (sock : SocketAt s z) (online : z.phase = .online) (params : PeerAt s peer)
    (packet : PacketAt s) :
    Guarded r k i t (stackPtr root).toNat fun l =>
      ∃ u ack, Boundary r l u ∧ Reach cfg (onAck z ack) ∧
        AfterRetire root s u cfg (onAck z ack) (d+10) vs := by
  obtain ⟨a,path,setup⟩ := beforeAck here access route sock reach params packet e.room
  refine Guarded.bind (e.follow ki it before path
    (by rw [position here]; decide) (by rw [position setup.here]; decide)) ?_
  intro j ij jt _ atAck
  obtain ⟨x,y,zs,frame⟩ := setup.here.frame
  let ack := UInt32.ofBitVec (dword a 7)
  have depth := setup.here.depth
  have room := e.room
  refine Guarded.bind
    (e.ack (d := d) (Nat.le_trans ki ij) jt atAck frame setup.access setup.socket
      online reach ack rfl (by omega) (by omega)) ?_
  rintro l jl lt _ ⟨b,atReturn,back⟩
  have pos : Http.Cpu.At b 0x9e9 :=
    ⟨back.frame.mapped,back.frame.ready,back.frame.wide,back.frame.rip⟩
  have hb := setup.here.afterCall pos back.sp back.saved back.writes.change
  obtain ⟨u,reloadPath,keep,payload⟩ := reload hb back.access (setup.packet.after back)
  rcases e.follow (by omega) lt atReturn (reloadPath.pollAt _) (by rw [pos.ip]; decide)
      (by rw [reloadPath.ip]; decide) with cut | ⟨m,lm,mt,steps,clean,above,last⟩
  · exact .inl cut
  have cu := hb.readOnly reloadPath.toProtectedPath.pollPath (keep 4 (by decide)) (keep 5 (by decide))
  have w : Writes a b (stackPtr a).toNat 80 := Writes.ack back.writes (by omega)
  have same : SameTransport b u := by intro x _; rw [reloadPath.mem]
  have kept : Kept b u := fun r hr => keep r
    ((show ∀ i ∈ preserved, i ∉ ([0,10,11] : List Reg) by decide) r hr)
  obtain ⟨pp,remote⟩ := setup.peer
  have through := back.writes.change.then (Binary.Change.still reloadPath.mem)
  refine .inr ⟨m,lm,mt,steps,clean,above,u,ack,last,back.reach,⟨cu,thenKept setup.saved (thenKept back.saved kept),
    (setup.writes.join (w.grow (by omega) (by omega))).join (.still reloadPath.mem),
    back.access.same reloadPath.mem,setup.route.keep through (by decide),
    back.socket.preserve back.reach.tracked.valid.1 same,
    ⟨pp,(back.writes.peer remote).preserve same⟩,?_,payload⟩⟩
  rw [reloadPath.mem,back.writes.load Global.state 32 (by decide),setup.state]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
