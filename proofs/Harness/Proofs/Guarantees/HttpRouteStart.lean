import Harness.Proofs.Guarantees.HttpRoutePhysical
import Harness.Proofs.Guarantees.HttpRouteFlow
import Harness.Proofs.ServiceHighPostEntry
import Harness.Proofs.ProcessTransportServiceJournal

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline Harness.Proofs.Headline.Transport
open Harness.Spec.ServiceSecurity (setupOrder confirmation)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http.Cpu
open Secure (globalEnd startedAddr connectedAddr verifiedAddr)

open ServiceElf.Ops

theorem runAt {r : KernelRun} {k n : Nat} {key : Bytes}
    (start : AppWalk.SecureStartJournal) (rt : Routines r k n)
    (run : HighMain.Run r k (k+n)) (keyed : Main.bootKey r k = some key) :
    Run r k n key := by
  intro m root caller s loop wire earlier post ready fresh
  obtain ⟨z,link,rest⟩ := ready
  have p : Request r k n m key wire earlier s := by
    refine ⟨run,keyed,fresh,post.ready,?_⟩
    have := post.source.ctx.stack
    have := post.call.distance
    change 0x103ef1000 + 2304 ≤ _
    omega
  have first : Outgoing r k m m key wire earlier [] := .first fresh
  have hi := Nat.le_of_add_le_add_left link.bound
  have cut := first.current.cut (s := s) first.lower hi first.calls
  obtain ⟨u,entry,a,push,path⟩ := HighPost.enterStart p.ready
  have f := p.ready.input.frame
  have edge := ServiceStep.ofStep (savedAt f) (op1a82 f.wide) ⟨f.rip,f.bank.room⟩
    (pinned1a82 f.wide) push.step (flow := by rw [push.rip]; decide)
  rcases link.serviceStep run.horizon run.view run.forms edge (by rw [push.rip]; decide) with
    done | ⟨i,lt,after⟩
  · exact cut done
  rcases after.walkQuiet run.horizon (run.horizon.simulates run.view run.forms) path
      (by rw [entry.point.rip]; decide) with done | ⟨j,step,next,_⟩
  · exact cut done
  obtain ⟨room,same,cleared,address⟩ := HighPost.startArgs entry p.high rest (by rw [keyed]; rfl)
  have socket := rest.socket.preserve link.reach.tracked.valid.1 same
  obtain ⟨ed,pin⟩ := run.pin
  have present : Main.bootKey r k ≠ none := by rw [keyed]; simp
  rcases start pin run.horizon run.view run.tls run.forms run.dispatch run.sends present
      next socket rest.idle cleared address entry.point entry.arg entry.access entry.room room with
    ⟨silent,calls⟩ | ⟨l,y,v,ok,later,back,h,setup⟩
  · exact (first.current.quiet hi silent).stop hi calls
  obtain ⟨q,delta⟩ := HighPost.resumeStart entry h.here h.sp h.kept h.delta
  have out := first.move (by omega) back
  cases ok with
  | false =>
    have no : dword v 0 = 0 := by rw [dword,h.answer]; rfl
    exact HttpRoute.reject rt p out (restart back) (.failedStart h) q.frame delta (.inl rfl)
      no (fun ne => (ne rfl).elim)
  | true =>
    have yes : dword v 0 ≠ 0 := by rw [dword,h.answer]; decide
    rcases h.connection with ⟨bad,_⟩ | ⟨connected,started,peer,session⟩
    · contradiction
    have online : Online r k n m l y peer v :=
      ⟨⟨restart session.link,session.online,session.network⟩,setupEarlier (setup rfl) (by omega),
        h.verified,started,connected⟩
    exact HttpRoute.beginTurn rt p online out q delta yes

theorem physicalRun (start : AppWalk.SecureStartJournal) (turn : AppEntry.TurnJournal)
    (buffer : BufferGuest) (send : AppSend.JournalRun)
    (response : ∀ {r : KernelRun} {k n : Nat}, HighMain.Run r k (k+n) → Main.bootKey r k ≠ none →
      HighHttp.ResponseTrace (parserJournal r k (k+n) (AppWalk.config r k)))
    (erase : HighMain.PostErases) (finish : AppFinish.JournalWalk) :
    OnlineHistory.PhysicalRun := by
  intro r k n key run keyed
  have present : Main.bootKey r k ≠ none := by rw [keyed]; simp
  intro m root caller s loop wire earlier post ready fresh
  exact runAt start ⟨turn,buffer,send,response run present,erase,finish⟩ run keyed
    post ready fresh

end Harness.Proofs.ServiceObservable.HttpRoute
