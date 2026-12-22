import Harness.Proofs.ProcessTransportAppReadTrace

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead

theorem journalWalk (step : AppSend.JournalStep) (clock : JournalClock)
    (calls : JournalOnlineCalls) : JournalWalk := by
  intro r ed k n t cfg z peer root pin cut first view tls key forms session point arg len space
  change Outcome r k n t cfg z root
  have w : Audit r k t := ⟨⟨⟨ed,pin⟩,cut,first,view,tls,key,forms⟩,clock,step,calls⟩
  have bound := session.link.bound
  have initial : Log r (k+n) (k+n) [] := ⟨.quiet (Nat.le_refl _) (fun _ lo hi => by omega),.empty⟩
  obtain ⟨s,path,same,state⟩ := start point arg len space
  rcases w.walk session path.clean same with done | ⟨i,le,live⟩
  · exact stopped bound done
  rcases state with denied | verified
  · exact w.failed live le (by omega) rfl initial denied
  obtain ⟨x,push,edge⟩ := firstClock verified.point
  rcases w.timer live verified.point push edge with done | ⟨j,b,lt,after,pb,timer,_⟩
  · exact stopped bound done
  obtain ⟨c,test,unchanged,check⟩ := verified.checked pb timer
  rcases w.walk after test.clean unchanged with done | ⟨l,ord,before⟩
  · exact stopped bound done
  rcases check with late | req
  · exact w.failed before (by omega) (by omega) rfl initial late
  rcases w.invoke before req with done | ⟨o,y,p,d,later,next,prior,back,quiet,read,events⟩
  · exact stopped bound done
  exact w.returned next (by omega) prior req back quiet read events

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
