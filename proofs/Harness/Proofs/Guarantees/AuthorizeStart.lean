import Harness.Proofs.Guarantees.AuthorizeStartSpec
import Harness.Proofs.HighMainBootJournal
import Harness.Proofs.ProcessTransportColdWalk
import Harness.Proofs.ProcessTransportCursorJournalWalk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

theorem startAtCuts (startup : Slot.ProcessLaunch.ServiceStartup)
    (clock : HighMain.BootClock) (token : HighMain.TokenReturn) : StartAtCuts := by
  intro r k n run
  obtain ⟨_,pin⟩ := run.pin
  have first := startup (r := r) pin.1 run.first
  obtain ⟨s,guest⟩ := first.guest
  have entry : Boundary r k s :=
    ⟨first.visit.1,first.clear,first.root,first.mapped,guest.agree _⟩
  have initial : JournalLinked k r k 0 (k+n) (AppWalk.config r k) {} s :=
    ⟨entry,.initial,Nat.le_add_right _ _,fun _ lo hi => by omega,.empty⟩
  obtain ⟨root,main,_,_,_,_,a,_,b,_,c,_,d,_,e⟩ := coldTrace guest
  have walk : CertWalk s root := .cons a (.cons b (.cons c (.cons d (.one e))))
  have safe : JournalTarget root.RIP := by rw [main.frame.rip]; decide
  have sim : Simulates r k (k+n) :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  rcases initial.walkQuiet run.horizon sim walk safe with done | ⟨i,_,link,_⟩
  · exact .inl ⟨done.1,HighMain.StartupCalls.ofPost done.2⟩
  rcases HighMain.bootJournal token clock run guest main link with done |
      ⟨m,u,_,next,rest,supply,loaded,began,head,empty⟩
  · exact .inl done
  · exact .inr ⟨m,root,u,began,Nat.le_of_add_le_add_left next.bound,
      next,rest,supply,loaded,head,empty⟩

end Harness.Proofs.ServiceObservable.OnlineHistory
