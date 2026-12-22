import Harness.Proofs.HighMainEnterSpec
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessServiceCallsClock
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)
open ServiceTrace (regularBind)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem requestTrace (ordinary : ProtectedThrough) (sample : ServiceTrace.ClockThrough)
    (clock : ProtectedRequestClock) (post : ProtectedRequestPost)
    (invoke : PostEdge) (reject : ServiceTrace.Rejected) : ServiceTrace.Request := by
  intro r k t i z root s loop xs run live rest supply _loaded body here bytes status
  obtain ⟨x,y,a,start,call,space,resume⟩ := clock body here bytes status
  refine regularBind (ordinary run.horizon run.view run.forms start live.lo live.hi live.here
    (fun {_} dest => TlsEntrySp.Observation.offset dest call.request.pos.ip)) ?_
  intro j ij jt first issue
  have kj := Nat.le_trans live.lo ij
  refine regularBind (sample run call space kj jt issue) ?_
  rintro l jl lt second ⟨_,b,v,after,edge,answer⟩
  obtain ⟨u,tested,same,request,pc⟩ := resume (env := physicalEnv r k t) edge answer
  have kl := Nat.le_trans kj jl
  refine regularBind (ordinary run.horizon run.view run.forms tested kl lt after
    (fun {_} dest => TlsEntrySp.Observation.offset dest pc.ip (by split <;> decide))) ?_
  intro m lm mt third checked
  have im := Nat.le_trans (Nat.le_trans ij jl) lm
  have current := live.transport im mt ((first.join second).join third) checked
    (same.scratch live.scratch)
  split at pc
  · rename_i passed
    have valid : (Main.bootKey r k).isSome = true := by
      cases h : (Main.bootKey r k).isSome
      · simp [Main.checkTime,h] at passed
      · rfl
    obtain ⟨w,more,result⟩ := post supply request pc valid
    try dsimp only at result
    split at result
    · obtain ⟨caller,p,path,kept,step,write,posted⟩ := result
      refine regularBind (ordinary run.horizon run.view run.forms path current.lo mt checked
        (fun {_} dest => TlsEntrySp.Observation.next dest step)) ?_
      intro n mn nt earlier before
      have source := current.transport mn nt earlier before (kept.scratch current.scratch)
      refine ServiceTrace.Through.bind (invoke run source step write posted.call.frame.rip
        (more.scratch current.scratch)) ?_
      intro d _ hd _ entered
      exact .inr ⟨d,Nat.le_refl _,hd,.empty,caller,w,entered,(same.trans more).rest rest,posted⟩
    · obtain ⟨path,failed⟩ := result
      have ip : w.RIP = JobChannel.Startup.pcAt 0x4bf6 := by
        obtain ⟨_,_,atReject,_⟩ := failed
        exact atReject.ip
      refine regularBind (ordinary run.horizon run.view run.forms path current.lo mt checked
        (fun {_} dest => TlsEntrySp.Observation.offset dest ip)) ?_
      intro n mn nt earlier last
      have failedAt := current.transport mn nt earlier last (more.scratch current.scratch)
      exact ServiceTrace.Terminal.finish (reject run failedAt failed)
  · exact ServiceTrace.Terminal.finish (reject (root := root) run current ⟨_,request.ctx,pc,request.status⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
