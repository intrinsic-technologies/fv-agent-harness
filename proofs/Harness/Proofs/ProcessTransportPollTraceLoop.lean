import Harness.Proofs.ProcessTransportPollTracePacket
import Harness.Proofs.ProcessTransportPollTraceRx
import Harness.Proofs.ProcessTransportPollPointRx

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

theorem Replay.validate (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Round root s cfg z₀ z 0x7b7 (d+26) count vs) :
    Progress r k i t (stackPtr root).toNat cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := parsePacket q
  have dest : a.RIP.toNat < 0x100004c6e := by
    rcases result with reject | ⟨accept,_⟩
    · rw [reject.pos.ip]; decide
    · rw [accept.pos.ip]; decide
  refine Guarded.bind (e.network ki it before walk
    (by rw [q.pos.ip]; decide) dest) ?_
  intro j ij jt _ ha
  rcases result with reject | ⟨accept,pkt⟩
  · obtain ⟨b,mark,next⟩ := dropPacket reject
    refine Guarded.bind (e.network (Nat.le_trans ki ij) jt ha mark
      (by rw [reject.pos.ip]; decide) (by rw [next.pos.ip]; decide)) ?_
    intro m _ mt _ hb
    exact current mt hb next.reach (.inl next)
  · exact e.packet (Nat.le_trans ki ij) jt ha accept pkt

theorem Replay.receivePacket (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Round root s cfg z₀ z 0x785 (d+26) count vs) :
    Progress r k i t (stackPtr root).toNat cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  have depth := q.here.depth
  have room := e.room
  refine Guarded.bind
    (e.receive (d := d+24) ki it before f q.toIteration (by omega) (by omega)) ?_
  rintro j ij jt _ ⟨_,a,b,u,hu,issue,back,iter⟩
  have after : Round root u cfg z₀ z 0x797 (d+26) count vs :=
    ⟨Point.receive (n := d+24) q.toPoint issue back,iter⟩
  obtain ⟨v,walk,result⟩ := checkStatus after
  have dest : v.RIP.toNat < 0x100004c6e := by
    rcases result with timeout | fail | ok
    · rw [timeout.pos.ip]; decide
    · rw [fail.pos.ip]; decide
    · rw [ok.pos.ip]; decide
  refine Guarded.bind (e.network (Nat.le_trans ki ij) jt hu walk
    (by rw [after.pos.ip]; decide) dest) ?_
  intro m jm mt _ hv
  rcases result with timeout | fail | received
  · exact current mt hv timeout.reach (.inr (.inl timeout))
  · obtain ⟨w,err,failed⟩ := receiveFailure fail
    refine Guarded.bind (e.network (by omega) mt hv err
      (by rw [fail.pos.ip]; decide) (by rw [position failed.here]; decide)) ?_
    intro l _ lt _ hw
    exact current lt hw failed.reach (.inr (.inr failed))
  · exact e.validate (by omega) mt hv received

theorem Replay.loop (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Round root s cfg z₀ z 0x785 (d+26) count vs)
    (bound : count < 64) : Progress r k i t (stackPtr root).toNat cfg (Exit root cfg z₀ (d+26) vs) := by
  suffices go : ∀ fuel, ∀ {n count z s}, count < 64 → 64 ≤ count + fuel →
      k ≤ n → n ≤ t → Boundary r n s → Round root s cfg z₀ z 0x785 (d+26) count vs →
      Progress r k n t (stackPtr root).toNat cfg (Exit root cfg z₀ (d+26) vs) from
    go (64-count) bound (by omega) ki it before q
  intro fuel
  induction fuel with
  | zero =>
    intro n count z s bound room
    omega
  | succ fuel ih =>
    intro n count z s bound room kn nt atStart start
    refine Guarded.bind (e.receivePacket kn nt atStart start) ?_
    rintro m nm mt _ ⟨a,w,ha,reach,endAt⟩
    rcases endAt with edge | exit
    · obtain ⟨b,path,iter,keep⟩ := protectedNextIteration edge.pos edge.toIteration bound
      have point := edge.toPoint.readOnly path.toProtectedPath.pollPath (keep 4 (by decide)) (keep 5 (by decide))
      refine Guarded.bind (e.network (Nat.le_trans kn nm) mt ha path.pollNet
        (by rw [edge.pos.ip]; decide) (by rw [path.ip]; split <;> decide)) ?_
      intro l ml lt _ hb
      by_cases full : count+1 = 64
      · rw [ite_eq_left full] at point
        exact current lt hb reach (.inl point)
      · rw [ite_eq_right full] at point
        exact ih (count := count+1) (z := w) (by omega) (by omega) (by omega) lt hb ⟨point,iter⟩
    · exact current mt ha reach exit

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
