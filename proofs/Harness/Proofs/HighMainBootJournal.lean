import Harness.Proofs.HighMainBootJournalSpec
import Harness.Proofs.HighMainBootRoute
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorJournalClock
import Harness.Proofs.Guarantees.AuthorizeJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup (pcAt)
open Kernel.Spec.Guarantees.ProcessView (Away User)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n t i j l : Nat} {root s a issue : Slot.CPU}

private theorem startupGap (link : JournalLinked start r k n t (AppWalk.config r k) {} issue)
    (entered : Entered r (k+n) t issue)
    (call : Launch.Machine.Pending a issue (pcAt 0x49b8) (Slot.pageOf r k))
    (gap : Away r.state 0 (k+n) l) : StartupCut r start l := by
  have off : ¬ User r.state (k+n+1) 0 := by
    intro post
    have bad := post.1.symm.trans entered.call.2.2.1
    contradiction
  refine ⟨journalQuietAway link.quiet gap off,?_⟩
  intro d lo hi event
  rcases Nat.lt_trichotomy d (k+n) with prev | eq | later
  · exact .inl (link.calls d lo prev event)
  · subst d
    exact .inr ⟨link.toBoundary.number (i := 36) call.number,
      link.agree.regs.rip.symm.trans call.frame.rip⟩
  · exact (gap d later hi ⟨event.1,event.2.1⟩).elim

private theorem startupContinue (head : StartupCut r start j) (tail : JournalCut r j l) :
    StartupCut r start l :=
  ⟨head.1.join tail.1,head.2.append tail.2⟩

private theorem clockJournal (run : Run r k t)
    (link : JournalLinked (k+i) r k i t (AppWalk.config r k) {} s)
    (prior : StartupCut r start (k+i)) {x : Slot.CPU}
    (before : CertWalk s x) (clockStart : ClockStart r k root x) :
    StartupCut r start t ∨
      ∃ m u, i < m ∧ StartupLinked start r k m t u ∧
        AppWalk.Resting r k {} u ∧ Code.Supplies root ∧ Decode.Loaded root.external ∧
        ∃ began, Code.Header root u (Main.bootKey r k) (Main.start began) ∧
          Code.Prefix .requestHead u [] := by
  obtain ⟨y,trap,clock,resume⟩ := clockStart
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  have syscall : JournalTarget trap.RIP := by rw [clock.request.pos.ip]; decide
  rcases link.walkQuiet run.horizon sim (before.join clock.cert) syscall with done |
    ⟨l,le,issued,_⟩
  · exact .inl (startupContinue prior done)
  rcases issued.clockQuiet run.horizon run.view run.dispatch clock with done |
    ⟨j,b,v,lt,back,edge,reply,_⟩
  · exact .inl (startupContinue prior done)
  obtain ⟨u,after,head,empty,rest,supply,loaded⟩ :=
    resume (env := physicalEnv r k t) edge reply
  have top : JournalTarget u.RIP := by rw [empty.top.ip]; decide
  rcases back.walkQuiet run.horizon sim after top with done | ⟨m,later,last,_⟩
  · exact .inl (startupContinue prior done)
  have total := startupContinue prior last.cut
  exact .inr ⟨m,u,by omega,⟨last.toBoundary,last.reach,last.bound,total.1,total.2⟩,
    rest,supply,loaded,v.ns.toNat,head,empty⟩

theorem bootJournal (token : TokenReturn) (guest : BootClock) : BootJournal := by
  intro r start k n t s root run entry cold link
  rcases guest entry cold with ⟨_,x,before,clock⟩ | ⟨_,a,issue,before,call,resume⟩
  · have fresh : JournalLinked (k+n) r k n t (AppWalk.config r k) {} root :=
      ⟨link.toBoundary,link.reach,link.bound,fun _ lo hi => by omega,.empty⟩
    exact clockJournal run fresh ⟨link.quiet,StartupCalls.ofPost link.calls⟩ before clock
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  have target : JournalTarget issue.RIP := by rw [call.frame.rip]; decide
  have site : CallbackSite issue.RIP := by rw [call.frame.rip]; decide
  rcases link.walkQuiet run.horizon sim before target with done | ⟨l,le,issued,_⟩
  · exact .inl ⟨done.1,StartupCalls.ofPost done.2⟩
  rcases issued.issueQuiet run.horizon run.dispatch (readCode call) site with done |
    ⟨d,ld,_,here,entered,_⟩
  · exact .inl ⟨done.1,StartupCalls.ofPost done.2⟩
  rcases entered.later with gap | ⟨j,hi,ret⟩
  · exact .inl (startupGap here entered call gap)
  have ord := ret.next.order
  obtain ⟨m,rfl⟩ : ∃ m, j = k+m := ⟨j-k,by omega⟩
  have prior := startupGap here entered call ret.next.away
  obtain ⟨b,after,reply⟩ := token run.horizon run.view (by omega) hi here.toBoundary entered ret call
  obtain ⟨x,tail,clock⟩ := resume b reply
  have fresh : JournalLinked (k+m) r k m t (AppWalk.config r k) {} b :=
    ⟨after,here.reach,hi,fun _ lo hi => by omega,.empty⟩
  rcases clockJournal run fresh prior tail clock with done | ⟨p,u,lt,last⟩
  · exact .inl done
  · exact .inr ⟨p,u,by omega,last⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
