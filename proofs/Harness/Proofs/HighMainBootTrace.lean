import Harness.Proofs.HighMainBootProtectedSpec
import Harness.Proofs.ProcessTransportColdThroughSpec
import Harness.Proofs.ProcessTransportColdGuard
import Harness.Proofs.ProcessServiceCallsClock
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessScrubScratch
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open JobChannel.Startup
open _root_.Harness.Proofs.ProcessScrub (Scratch ProtectedThrough)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem boot (cold : ColdBefore) (page : HighMain.BootPage) (reach : ColdThrough)
    (bootPath : HighMain.ProtectedBoot) (ordinary : ProtectedThrough) (clock : ClockThrough) :
    Boot := by
  intro r k t s run guest here
  obtain ⟨root,main,initial,initialStores⟩ := cold guest
  have plan := (page main).prepend initial initialStores
  rcases reach run.horizon run.view run.forms guest here plan with
    ⟨steps,miss,_⟩ | ⟨i,ki,it,steps,v,⟨u,launch,entry,mac⟩,atPage,a,lo,eq,arrival⟩
  · exact .inl ⟨steps,fun call => (miss call).elim⟩
  have scratch := (Scratch.loads (s := root) main.loads).launched entry launch
  have live : Live r k t i v := by
    refine ⟨⟨ki,it,atPage,history steps it atPage,scratch⟩,a,lo,by omega,arrival,?_⟩
    rintro ⟨j,aj,ji,_⟩
    omega
  obtain ⟨x,y,trap,before,call,high,resume⟩ := bootPath guest main launch entry mac
  refine Through.prepend ?_ ki steps
  refine regularBind (ordinary run.horizon run.view run.forms before ki it atPage
    (fun {_} dest => TlsEntrySp.Observation.offset dest call.request.pos.ip)) ?_
  intro m im mt enter issued
  have km := Nat.le_trans ki im
  refine regularBind (clock run call high km mt issued) ?_
  rintro j mj jt ticking ⟨_,b,value,returned,edge,reply⟩
  obtain ⟨w,after,head,empty,rest,supply,loaded,first⟩ :=
    resume (env := physicalEnv r k t) edge reply
  refine regularBind (ordinary run.horizon run.view run.forms after
    (Nat.le_trans km mj) jt returned
    (fun {_} dest => TlsEntrySp.Observation.offset dest first.top.ip)) ?_
  intro l jl lt leave last
  have bound : 0x100166691 ≤ Launch.Machine.srcEnd := by decide
  have room := launch.frame.high
  have kept := scratch.move first.delta (by omega)
  have ready := live.transport (Nat.le_trans im (Nat.le_trans mj jl)) lt
    ((enter.join ticking).join leave) last kept
  exact .inr ⟨l,Nat.le_refl _,lt,.empty,root,w,value.ns.toNat,ready,rest,supply,loaded,
    head,empty,main.sp⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
