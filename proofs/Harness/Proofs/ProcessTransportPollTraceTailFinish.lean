import Harness.Proofs.ProcessTransportPollTraceTailClock
import Harness.Proofs.ProcessTransportPollTraceTailExit
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportPush
import Harness.Proofs.ProcessTransportPushSkip
import Harness.Proofs.ProcessTransportPollSend
import Harness.Proofs.Broker.ScratchSpace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.TraceTail
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.ProcessScrub (helperCleanStackThrough certQuiet)
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d j : Nat} {s u root : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Context.error (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Failed root s cfg z₀ z (d+26) (pcAt j :: vs)) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨u,f,path,stable,saved,sp,ans,mem⟩ :=
    q.here.traceErrorExit (Nat.lt_trans c.limit (by decide)) c.safe c.target
  obtain ⟨_,_,_,start⟩ := q.here.frame
  have low : u.RIP.toNat < 0x100004c6e := by rw [f.rip]; exact c.limit
  rcases helperCleanStackThrough ServiceTrace.advanceThrough certQuiet
      c.run.horizon c.run.view c.run.forms path stable (by rw [start.rip]; decide)
      h.lo h.hi h.here (fun {_} dest => TlsEntrySp.Observation.low dest low) with cut |
      ⟨m,nm,mt,steps,last,clean,above⟩
  · exact .inl cut
  have later : n < m := by
    refine Nat.lt_of_le_of_ne nm ?_
    rintro rfl
    have same : stackPtr u = stackPtr s :=
      (last.agree.regs.gpr ⟨4,by decide⟩).trans (h.here.agree.regs.gpr ⟨4,by decide⟩).symm
    rw [same] at sp
    have depth := q.here.depth
    have impossible := congrArg BitVec.toNat sp
    rw [BitVec.toNat_add,show (8 : CoreTransfer.Word).toNat = 8 by rfl] at impossible
    have := (stackPtr root).isLt
    omega
  have delta : Binary.Change s u Binary.floor Binary.floor := .still mem
  have access := q.access.keep delta
  have route := q.route.keep delta (by decide)
  have dead := Dead.keep q.dead delta (.inl (by decide))
  have writes := q.writes.join (.still mem)
  refine .inr ⟨m,nm,mt,steps,later,u,z,last,q.reach,?_,?_,clean,above.mono (Nat.zero_le _)⟩
  · intro online
    obtain ⟨socket,p,peer⟩ := q.sender (q.online online)
    exact ⟨f,sp,saved,writes,q.same,access,route,
      socket.keep q.reach.tracked.valid.1 delta (by decide),⟨p,peer.keep delta (by decide)⟩,
      q.online online,q.reach,fun _ => dead,fun _ => dead⟩
  · intro _ atSyn
    subst j
    have neg : (dword u 0).msb ≠ false := by rw [dword,ans]; decide
    exact ⟨f,sp,saved,writes,q.same,q.reach,q.phase,access,route,
      fun pos => False.elim (neg pos),fun pos => False.elim (neg pos),
      fun pos => False.elim (neg pos)⟩

private theorem Context.leavePush (c : Context r k t d j root vs)
    (h : Tick r k n t s) (q : Snapshot s cfg z)
    (f : Launch.Machine.Frame s 0xceb 0 (pcAt j :: vs))
    (saved : Kept root s) (sp : stackPtr s = stackPtr root)
    (writes : Writes root s (stackPtr root).toNat 280)
    (same : Preserved z₀ z) (online : z₀.phase = .online → z.phase = .online)
    (dead : Dead root → Dead s) : Result r k n t j root vs cfg z₀ := by
  have frame : Launch.Machine.Frame s 0xceb 25 (pcAt j :: vs) :=
    ⟨f.mapped,f.wide,f.ready,f.rip,by
      rw [sp]
      exact (c.frame.bank.free.fewer (k := 25) (by omega)).move writes.change,f.bank.used⟩
  have high : Launch.Machine.srcEnd + 280 ≤ (stackPtr s).toNat := by rw [sp]; exact c.room
  rcases q.phase with syn | live
  · have state := q.socket.state
    rw [syn] at state
    have st : memLoad s.external netState 32 = 1 := state
    have idle : TracePushIdle := c.idle
    rcases idle (d := 20) c.run h.lo h.hi h.here q.reach frame (q.access.read (by decide))
        (by rw [st]; decide) c.limit c.safe c.target (by omega) with done |
        ⟨m,nm,mt,steps,lt,u,last,reach,fr,kept,back,_,delta,clean,above⟩
    · exact .inl done
    obtain ⟨x,free,len⟩ := frame.bank.free.reserve (n := 20) (i := 5)
    have low := free.low
    have room : Binary.floor ≤ (stackPtr s).toNat-40 := by omega
    have after := q.stack delta room
    have w := writes.join (.stack delta room
      (Nat.le_of_eq (congrArg BitVec.toNat sp)) (by rw [sp]; omega))
    refine .inr ⟨m,nm,mt,steps,lt,u,z,last,reach,?_,?_,clean,by rw [sp] at above; exact above⟩
    · intro start
      exact False.elim (by have := online start; rw [syn] at this; contradiction)
    · intro _ atSyn
      subst j
      exact ⟨fr,by rw [back,sp],Binary.thenKept saved kept,w,same,after.reach,after.phase,
        after.access,after.route,fun _ => after.socket,fun _ => after.size,fun _ => after.peer⟩
  · obtain ⟨peer,params⟩ := q.peer live
    have active : TracePushOnline := c.active
    rcases active (d := 0) c.run h.lo h.hi h.here q.reach frame
        q.access q.route q.socket params live c.limit c.safe c.target (by omega) with done |
        ⟨m,nm,mt,steps,lt,u,v,last,reach,res,clean,above⟩
    · exact .inl done
    have w := writes.join (res.writes.poll.grow
      (Nat.le_of_eq (congrArg BitVec.toNat sp)) (by rw [sp]; omega))
    have final : stackPtr u = stackPtr root + 8 := by rw [res.sp,sp]
    have keep := Binary.thenKept saved res.saved
    have seq := same.trans res.same
    refine .inr ⟨m,nm,mt,steps,lt,u,v,last,reach,?_,?_,clean,by rw [sp] at above; exact above⟩
    · exact fun _ => ⟨res.frame,final,keep,w,seq,res.access,res.route,res.socket,
        res.peer,res.online,res.reach,res.failed,fun prior => res.dead (dead prior)⟩
    · intro _ atSyn
      subst j
      obtain ⟨p,atPeer⟩ := res.peer
      exact ⟨res.frame,final,keep,w,seq,res.reach,.inr res.online,res.access,res.route,
        fun _ => res.socket,fun _ => atPeer.size,fun _ _ => ⟨p,atPeer⟩⟩

theorem Context.leave (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xb7b (d+26) (pcAt j :: vs)) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,fr,path,stable,kept,sp,mem⟩ := q.here.tracePushExit
  have delta : Binary.Change s a Binary.floor Binary.floor := .still mem
  refine c.follow h path (stable.mono (Nat.zero_le _))
    (by rw [q.pos.ip]; decide) (by rw [fr.rip]; decide) ?_
  intro m ha
  exact c.leavePush ha (q.toSnapshot.stack delta (Nat.le_refl _))
    fr kept sp (q.writes.join (.still mem)) q.same q.online
    (fun dead => Dead.keep (q.dead dead) delta (.inl (by decide)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.TraceTail
