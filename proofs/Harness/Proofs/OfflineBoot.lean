import Harness.Proofs.OfflineRead
import Harness.Proofs.HighMainBootRoute
import Harness.Proofs.ProcessTransportColdGuestSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open _root_.Harness.Proofs.Headline.Offline (Silent)
open Slot.ProcessLaunch (ServiceAtFirst)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] Main.bootKey _root_.Harness.Spec.Runtime.Run.state

theorem silence {r : KernelRun} {k t : Nat}
    (exec : Execution r k t) (paths : ReadPaths)
    (cold : ColdGuest) (boot : HighMain.BootClock) (token : HighMain.TokenReturn)
    (hi : k ≤ t) (start : ServiceAtFirst r k) (absent : Main.bootKey r k = none) :
    Silent r k t := by
  obtain ⟨s,guest⟩ := start.guest
  have here : Boundary r k s :=
    ⟨start.visit.1,start.clear,start.root,start.mapped,guest.agree _⟩
  have initial := Position.start hi here
  obtain ⟨root,entry,main⟩ := cold guest
  suffices finish : ∀ {i} {v x : Slot.CPU}, Position r k t i v → CertWalk v x →
      HighMain.ClockStart r k root x → Silent r k t by
    rcases boot guest main with ⟨_,x,work,clock⟩ | ⟨_,a,issue,work,call,resume⟩
    · exact finish initial (entry.join work) clock
    have site : Outside issue := by
      unfold Outside
      rw [call.frame.rip]
      decide
    rcases initial.walk exec.horizon exec.view exec.forms (entry.join work) site with
      done | ⟨_,_,before⟩
    · exact done
    rcases before.issue exec.horizon exec.view (HighMain.readCode call) with
      done | ⟨j,_,_,here,entered⟩
    · exact done
    have number := here.here.number (i := 36) call.number
    have quiet {m} (gap : Kernel.Spec.Guarantees.ProcessView.Away r.state 0 j m) :
        Silent r k m := here.noSend (by rw [number]; decide) entered.call gap
    rcases entered.later with gap | ⟨l,lt,ret⟩
    · exact quiet gap
    obtain ⟨b,back,read⟩ := token exec.horizon exec.view here.lo lt here.here entered ret call
    obtain ⟨x,tail,clock⟩ := resume b read
    have returned : Position r k t l b :=
      ⟨Nat.le_trans here.lo (Nat.le_of_lt ret.next.order),lt,back,quiet ret.next.away,
        here.startupHistory (.inr number) ret.next.away⟩
    exact finish returned tail clock
  rintro i v x current work ⟨_,a,call,resume⟩
  have site : Outside a := by
    unfold Outside
    rw [call.request.pos.ip]
    decide
  rcases current.walk exec.horizon exec.view exec.forms
      (work.join call.cert) site with done | ⟨_,_,before⟩
  · exact done
  rcases before.clock exec.horizon exec.view call with
    done | ⟨_,_,_,_,after,syscall,response⟩
  · exact done
  obtain ⟨u,path,h,buf,_⟩ := resume (env := physicalEnv r k t) syscall response
  rw [absent] at h
  have last : Outside u := by
    unfold Outside
    rw [buf.top.ip]
    decide
  rcases after.walk exec.horizon exec.view exec.forms path last with done | ⟨_,_,ready⟩
  · exact done
  · exact receiveHeader exec paths ready h buf

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
