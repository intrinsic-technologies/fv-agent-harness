import Harness.Proofs.ServiceHighPostTraceFlow
import Harness.Proofs.ServiceHighPostEntry
import Harness.Proofs.ProcessSlotServiceStack
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessScrubPost
import Harness.Proofs.ProcessScrubPhysical

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular Step AtCall Cut Completed protectedThrough)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n i t j : Nat} {s u : Slot.CPU} {key body : Bytes} {z : Socket}

theorem startStack (p : Setup r k t s) (entry : StartEntry s u (pcAt 0x4aed) key body) :
    stackPtr u = 0x103fef978 ∧ stackPtr u + 8 = stackBuf u := by
  obtain ⟨a,q,c⟩ := entry.frame
  obtain ⟨_,_,dist,sp⟩ := q.frame.descend c (n := 17) (by decide)
  exact ⟨p.callee q.frame dist,by rw [sp,q.frame.aligned,stackBuf,stackBuf,c.push.keep 5 (by decide)]⟩

theorem enter (rt : Routines) (p : Setup r k t s) (c : Current r k n i t z s)
    (rest : AppWalk.Resting r k z s) (valid : (Main.bootKey r k).isSome = true)
    (ready : PostReady s (pcAt 0x4aed) key body) : Outcome r k n i t s := by
  obtain ⟨u,a,entry,push,path⟩ := rt.entry ready
  apply ServiceTrace.Through.bind (rt.edges.push p.run c.lo c.hi c.here ready.input.frame
    p.stack push)
  intro l il lt _ pushed
  have atPush := c.next il lt pushed c.reach
  apply ServiceTrace.Through.bind (protectedThrough ServiceTrace.advanceThrough rt.quiet
    p.run.horizon p.run.view p.run.forms path atPush.lo atPush.hi atPush.here
    (fun {_} dest => TlsEntrySp.Observation.offset dest entry.point.rip))
  intro j lj jt _ there
  have next := atPush.next lj jt there c.reach
  have high : Secure.globalEnd + 2304 ≤ (stackPtr s).toNat := by rw [p.stack]; decide
  obtain ⟨room,same,cleared,address⟩ := startArgs entry high rest valid
  have socket := rest.socket.preserve c.reach.tracked.valid.1 same
  obtain ⟨stack,aligned⟩ := startStack p entry
  apply ServiceTrace.Through.bind (rt.start p.run next.lo next.hi next.here next.reach p.keyed
    socket rest.idle cleared address entry.point entry.arg entry.access entry.room room stack aligned)
  rintro m jm mt _ ⟨y,v,ok,here,reach,h,history,allocator,prior⟩
  have later := next.next jm mt here reach
  obtain ⟨q,delta⟩ := resumeStart entry h.here h.sp h.kept h.delta
  cases ok with
  | false =>
    have no : dword v 0 = 0 := by rw [dword,h.answer]; rfl
    exact Trace.reject rt p later (.failedStart h) history allocator prior q.frame delta (.inl rfl)
      no (fun ne => (ne rfl).elim)
  | true =>
    have yes : dword v 0 ≠ 0 := by rw [dword,h.answer]; decide
    rcases h.connection with ⟨bad,_⟩ | ⟨connected,started,phase,peer,net⟩
    · contradiction
    exact Trace.beginTurn rt p ready later ⟨phase,net,started,connected⟩
      (history connected) (allocator started) (prior started) q delta yes

private theorem includeCall {l : Nat} (h : Step r k t j)
    (steps : ServiceTrace.During (Regular r k t) (j+1) l) :
    ServiceTrace.During (Step r k t) j l := by
  intro a ja al
  rcases Nat.eq_or_lt_of_le ja with rfl | later
  · exact h
  · exact (steps a later al).1

theorem post (stack : ServiceStack.PostingStack) (rt : Routines) : ServiceTrace.Post := by
  intro r k t j z root caller s loop wire run edge rest _ _ posting sp reach
  have keyed : Main.bootKey r k ≠ none := by
    intro eq
    have valid := posting.source.valid
    rw [eq] at valid
    contradiction
  have p : Setup r k t s := ⟨run,keyed,stack posting sp⟩
  have start : Current r k (j+1) (j+1) t z s :=
    ⟨edge.live.lo,Nat.le_refl _,edge.live.hi,edge.live.here,reach⟩
  rcases Trace.enter rt p start rest posting.source.valid posting.ready with ⟨steps,quiet⟩ |
    ⟨l,lo,hi,steps,a,u,y,raw,ja,eq,user,here,after,result⟩
  · have call := edge.close (fun h => (quiet h).elim)
    exact .inl ⟨includeCall call steps,Cut.quiet quiet⟩
  · subst l
    have done : Completed r j t :=
      Completed.ofPostBack ja hi edge.live.here user here result.toPostBack posting.arena
    have live := edge.live.transport lo hi steps here
      (_root_.Harness.Proofs.ProcessScrub.Scratch.ofPostBack result.toPostBack posting.arena)
    exact .inr ⟨a+1,Nat.le_trans (Nat.le_succ _) lo,hi,
      includeCall (edge.close (fun _ => done)) steps,u,y,raw,live,result,after⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
