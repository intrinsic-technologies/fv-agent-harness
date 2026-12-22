import Harness.Proofs.ProcessTransportAppReadOnline
import Harness.Proofs.ProcessTransportAppReadClock
import Harness.Proofs.ProcessAppSendSteps

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {root s d : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Wire.returned (w : Wire r k t) (h : Live r k n t cfg z peer d (0 ≤ (dword d 0).toInt))
    (req : Request root s 0x17c7) (res : Resumed s d (bank root)) :
    WireFromTls r t ∨ ∃ m v bs, n < m ∧ Live r k m t cfg z peer v (bs ≠ []) ∧ Result root v bs := by
  rcases req.count res with ⟨u,path,exit,_⟩ | ⟨e,raw,path,good⟩
  · rcases h.walk w.path w.horizon w.view w.forms path.clean
        (by rw [res.point.rip]; decide) (unchanged path.mem) with done | ⟨l,le,live⟩
    · exact .inl done
    rcases w.finish live exit with done | ⟨m,v,lt,last,result⟩
    · exact .inl done
    exact .inr ⟨m,v,[],by omega,⟨last.session,last.eligible,fun ne => (ne rfl).elim⟩,result⟩
  rcases h.walk w.path w.horizon w.view w.forms path.clean
      (by rw [res.point.rip]; decide) (unchanged path.mem) with done | ⟨l,le,live⟩
  · exact .inl done
  obtain ⟨x,push,edge⟩ := secondClock good.point
  rcases live.timer w.clock w.horizon w.view w.forms good.point push edge
      with done | ⟨o,f,lt,after,pf,timer,_⟩
  · exact .inl done
  obtain ⟨u,mask,_,exit,_⟩ := good.masked pf timer
  rcases after.walk w.path w.horizon w.view w.forms mask.clean
      (by rw [pf.rip]; decide) (unchanged mask.mem) with done | ⟨q,ord,ready⟩
  · exact .inl done
  rcases w.finish ready exit with done | ⟨m,v,more,last,result⟩
  · exact .inl done
  exact .inr ⟨m,v,_,by omega,
    ⟨last.session,last.eligible,fun _ => last.clear (Int.le_of_lt good.good.1)⟩,result⟩

theorem walk (calls : OnlineCalls) : Walk := by
  intro r ed k n t cfg z peer root pin cut first view tls key forms _ send session eligible
    point arg len space
  have w : Wire r k t := ⟨⟨⟨ed,pin⟩,cut,first,view,tls,key,forms⟩,send,clock AppSend.unsentWalk,
    AppSend.unsentWalk,AppSend.unsentStep,calls⟩
  have h : Live r k n t cfg z peer root True := ⟨session,eligible.eligible,fun _ => eligible⟩
  obtain ⟨s,path,same,state⟩ := start point arg len space
  rcases h.walk w.path cut view forms path.clean (by rw [point.rip]; decide) same
      with done | ⟨i,le,live⟩
  · exact .inl done
  rcases state with denied | verified
  · rcases w.finish live denied with done | ⟨m,v,lt,last,result⟩
    · exact .inl done
    exact .inr ⟨m,z,peer,v,[],by omega,last.session,last.eligible,fun _ => last.clear trivial,rfl,result⟩
  obtain ⟨x,push,edge⟩ := firstClock verified.point
  rcases live.timer w.clock cut view forms verified.point push edge
      with done | ⟨j,b,lt,after,pb,timer,_⟩
  · exact .inl done
  obtain ⟨c,test,unchanged,check⟩ := verified.checked pb timer
  rcases after.walk w.path cut view forms test.clean (by rw [pb.rip]; decide) unchanged
      with done | ⟨l,ord,before⟩
  · exact .inl done
  rcases check with late | req
  · rcases w.finish before late with done | ⟨m,v,more,last,result⟩
    · exact .inl done
    exact .inr ⟨m,z,peer,v,[],by omega,last.session,last.eligible,fun _ => last.clear trivial,rfl,result⟩
  rcases w.invoke before req with done | ⟨o,y,p,d,later,next,prior,back⟩
  · exact .inl done
  rcases w.returned next req back with done | ⟨m,v,bs,more,last,result⟩
  · exact .inl done
  exact .inr ⟨m,y,p,v,bs,by omega,last.session,last.eligible,last.clear,prior,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
