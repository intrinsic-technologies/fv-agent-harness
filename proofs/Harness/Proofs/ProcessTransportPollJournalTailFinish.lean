import Harness.Proofs.ProcessTransportPollJournalTailClock
import Harness.Proofs.ProcessTransportPollTailExit
import Harness.Proofs.ProcessTransportJournalPush
import Harness.Proofs.ProcessTransportPollSend
import Harness.Proofs.Broker.ScratchSpace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.JournalTail
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {origin k n t d j : Nat} {s u root : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Context.error (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Failed root s cfg z₀ z (d+26) (pcAt j :: vs)) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨u,f,path,saved,sp,ans,mem⟩ := q.here.errorExit c.limit c.safe
  have target : JournalTarget u.RIP := by rw [f.rip]; exact c.target
  cases path with
  | nil =>
    have depth := q.here.depth
    have impossible := congrArg BitVec.toNat sp
    rw [BitVec.toNat_add,show (8 : CoreTransfer.Word).toNat = 8 by rfl] at impossible
    have := (stackPtr root).isLt
    omega
  | cons first rest =>
    rcases h.stepQuiet c.horizon c.run first (rest.source target) with done | ⟨i,lt,hi,quiet⟩
    · exact .inl done
    rcases hi.walkQuiet c.horizon c.run rest target with done | ⟨m,le,last,after⟩
    · exact .inl done
    have delta : Binary.Change s u Binary.floor Binary.floor := .still mem
    have access := q.access.keep delta
    have route := q.route.keep delta (by decide)
    have dead := Dead.keep q.dead delta (.inl (by decide))
    have writes := q.writes.join (.still mem)
    refine .inr ⟨m,u,z,by omega,last,?_,?_,quiet.join after⟩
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
    (h : JournalLinked origin r k n t cfg z s) (q : Snapshot s cfg z)
    (f : Launch.Machine.Frame s 0xceb 0 (pcAt j :: vs))
    (saved : Kept root s) (sp : stackPtr s = stackPtr root)
    (writes : Writes root s (stackPtr root).toNat 280)
    (same : Preserved z₀ z) (online : z₀.phase = .online → z.phase = .online)
    (dead : Dead root → Dead s) : Result origin r k n t j root vs cfg z₀ := by
  have frame : Launch.Machine.Frame s 0xceb 25 (pcAt j :: vs) :=
    ⟨f.mapped,f.wide,f.ready,f.rip,by
      rw [sp]
      exact (c.frame.bank.free.fewer (k := 25) (by omega)).move writes.change,f.bank.used⟩
  rcases q.phase with syn | live
  · have state := q.socket.state
    rw [syn] at state
    have st : memLoad s.external netState 32 = 1 := state
    rcases h.pushIdle (d := 20) c.horizon c.run frame (q.access.read (by decide))
        (by rw [st]; decide) c.limit c.safe c.target with done | ⟨m,u,lt,last,quiet,fr,kept,back,_,delta⟩
    · exact .inl done
    obtain ⟨x,free,len⟩ := frame.bank.free.reserve (n := 20) (i := 5)
    have low := free.low
    have room : Binary.floor ≤ (stackPtr s).toNat-40 := by omega
    have after := q.stack delta room
    have w := writes.join (.stack delta room
      (Nat.le_of_eq (congrArg BitVec.toNat sp)) (by rw [sp]; omega))
    refine .inr ⟨m,u,z,lt,last,?_,?_,quiet⟩
    · intro start
      exact False.elim (by have := online start; rw [syn] at this; contradiction)
    · intro _ atSyn
      subst j
      exact ⟨fr,by rw [back,sp],Binary.thenKept saved kept,w,same,after.reach,after.phase,
        after.access,after.route,fun _ => after.socket,fun _ => after.size,fun _ => after.peer⟩
  · obtain ⟨peer,params⟩ := q.peer live
    rcases h.pushOnline (d := 0) c.horizon c.run c.view c.dispatch frame
        q.access q.route q.socket params live c.limit c.safe c.target with done | ⟨m,u,v,lt,last,res,quiet⟩
    · exact .inl done
    have w := writes.join (res.writes.poll.grow
      (Nat.le_of_eq (congrArg BitVec.toNat sp)) (by rw [sp]; omega))
    have final : stackPtr u = stackPtr root + 8 := by rw [res.sp,sp]
    have keep := Binary.thenKept saved res.saved
    have seq := same.trans res.same
    refine .inr ⟨m,u,v,lt,last,?_,?_,quiet⟩
    · exact fun _ => ⟨res.frame,final,keep,w,seq,res.access,res.route,res.socket,
        res.peer,res.online,res.reach,res.failed,fun prior => res.dead (dead prior)⟩
    · intro _ atSyn
      subst j
      obtain ⟨p,atPeer⟩ := res.peer
      exact ⟨res.frame,final,keep,w,seq,res.reach,.inr res.online,res.access,res.route,
        fun _ => res.socket,fun _ => atPeer.size,fun _ _ => ⟨p,atPeer⟩⟩

theorem Context.leave (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb7b (d+26) (pcAt j :: vs)) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨a,fr,path,kept,sp,mem⟩ := q.here.pushExit
  have delta : Binary.Change s a Binary.floor Binary.floor := .still mem
  exact c.follow h path (by rw [fr.rip]; decide) (fun ha => c.leavePush ha (q.toSnapshot.stack delta (Nat.le_refl _))
    fr kept sp (q.writes.join (.still mem)) q.same q.online
    (fun dead => Dead.keep (q.dead dead) delta (.inl (by decide))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.JournalTail
