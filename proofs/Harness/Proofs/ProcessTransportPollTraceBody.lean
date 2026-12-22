import Harness.Proofs.ProcessTransportPollTraceLoop
import Harness.Proofs.ProcessTransportPollTraceAboveSpec
import Harness.Proofs.ProcessTransportPollProtectedAvailable
import Harness.Proofs.ProcessTransportPollProtectedEntry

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

theorem Replay.available (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Point root s cfg z₀ z 0x76e (d+26) vs) :
    Progress r k i t (stackPtr root).toNat cfg (Exit root cfg z₀ (d+26) vs) := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨ptr,free,dist⟩ := f.bank.free.reserve (n := d+18) (i := 8)
  have low := free.low
  have room : Binary.floor + 64 ≤ (stackPtr s).toNat := by omega
  have depth := q.here.depth
  have rootRoom := e.room
  obtain ⟨x,y,a,w,call,clockRoom,upper,cont⟩ :=
    protectedAvailableCall (n := d+18) stablePush (physicalEnv r k t) f q.access (by omega)
  refine Guarded.bind (e.follow ki it before (w.mono (by omega))
    (by rw [q.pos.ip]; decide) (by rw [call.request.pos.ip]; decide)) ?_
  intro l il lt _ ha
  refine Guarded.bind
    (e.clock call clockRoom (by omega) (Nat.le_trans ki il) lt ha) ?_
  rintro m lm mt _ ⟨_,b,value,hb,edge,response⟩
  obtain ⟨u,walk,atU,sp,saved,delta⟩ := cont b value edge response
  have state := q.stack (size := 64) atU sp saved delta room
  refine Guarded.bind (e.follow (by omega) mt hb (walk.mono (by omega))
    (by rw [response.ip]; decide) (by rw [atU.ip]; split <;> decide)) ?_
  intro h mh ht _ hu
  split at state
  · obtain ⟨v,path,iter,keep⟩ := protectedBeginLoop state.pos
    have first : Round root v cfg z₀ z 0x785 (d+26) 0 vs :=
      ⟨state.readOnly path.toProtectedPath.pollPath (keep 4 (by decide)) (keep 5 (by decide)),iter⟩
    refine Guarded.bind (e.follow (by omega) ht hu (path.pollAt _)
      (by rw [state.pos.ip]; decide) (by rw [first.pos.ip]; decide)) ?_
    intro l hl lt _ hv
    exact e.loop (by omega) lt hv first (by decide)
  · obtain ⟨v,err,failed⟩ := availableFailure state
    refine Guarded.bind (e.network (by omega) ht hu err
      (by rw [state.pos.ip]; decide) (by rw [position failed.here]; decide)) ?_
    intro l _ lt _ hv
    exact current lt hv failed.reach (.inr failed)

theorem Replay.body (e : Replay r k t s) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (frame : Launch.Machine.Frame s 0x75d (d+35) vs)
    (snapshot : Snapshot s cfg z) : Progress r k i t (stackPtr s).toNat cfg (Exit s cfg z (d+26) vs) := by
  have room := e.room
  obtain ⟨a,walk,here,delta⟩ := protectedStart (n := d+26) stablePush frame (by omega)
  refine Guarded.bind (e.follow ki it before walk
    (by rw [frame.rip]; decide) (by rw [position here]; decide)) ?_
  intro j ij jt _ ha
  exact e.available (Nat.le_trans ki ij) jt ha (snapshot.enter here delta)

theorem Replay.finish (e : Replay r k t s) (tail : TraceTailCallAbove)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (frame : Launch.Machine.Frame s 0x75d (d+35) (pcAt j :: vs))
    (snapshot : Snapshot s cfg z) (limit : (pcAt j).toNat < 0x100004c6e)
    (safe : SafeReturn (pcAt j)) (target : ProtectedOffset j) :
    Guarded r k i t (stackPtr s).toNat fun l =>
      i < l ∧ ∃ u w, Boundary r l u ∧ Reach cfg w ∧
        (z.phase = .online → Online s u j vs cfg z w) ∧
        (z.phase = .sentSyn → j = 0x3b1 → Opening s u vs cfg z w) := by
  refine Guarded.bind (e.body ki it before frame snapshot) ?_
  rintro m im mt _ ⟨a,w,ha,reach,exit⟩
  rcases tail (d := d) e.run (Nat.le_trans ki im) mt ha reach frame exit limit safe target e.room with
      cut | ⟨l,ml,lt,steps,strict,u,v,last,reachable,online,opening,clean,above⟩
  · exact .inl cut
  exact .inr ⟨l,ml,lt,steps,clean,above,Nat.lt_of_le_of_lt im strict,u,v,last,reachable,online,opening⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
