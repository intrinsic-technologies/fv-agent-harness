import Harness.Proofs.ProcessTransportPollTraceBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem tracePollOnlineAbove (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegment) (tail : Poll.TraceTailCallAbove) : TracePollOnlineAbove := by
  intro r k i t d j s vs cfg z params run ki it before reach frame access route sock peer online
    limit safe target room
  have e : Poll.Trace.Replay r k t s := ⟨run,advance,quiet,send,room⟩
  have snapshot : Poll.Snapshot s cfg z :=
    ⟨access,route,reach,sock,.inr online,peer.size,fun _ => ⟨params,peer⟩⟩
  rcases e.finish (d := d) (j := j) tail ki it before frame snapshot limit safe target with
      cut | ⟨l,il,lt,steps,clean,above,strict,u,w,last,reachable,result,_⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,strict,u,w,last,reachable,result online,clean,above⟩

theorem tracePollOnline (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegment) (tail : Poll.TraceTailCallAbove) : TracePollOnline :=
  TracePollOnlineAbove.forget (tracePollOnlineAbove advance quiet send tail)

theorem tracePollOpening (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegment) (tail : Poll.TraceTailCallAbove) : TracePollOpening := by
  intro r k i t d s vs cfg z run ki it before reach frame access route sock syn size room
  have e : Poll.Trace.Replay r k t s := ⟨run,advance,quiet,send,room⟩
  have snapshot : Poll.Snapshot s cfg z := ⟨access,route,reach,sock,.inl syn,size,by simp [syn]⟩
  rcases e.finish (d := d) (j := 0x3b1) tail ki it before frame snapshot
      (by decide) (by decide) (by decide) with cut | ⟨l,il,lt,steps,clean,_,strict,u,w,last,reachable,_,result⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,strict,u,w,last,reachable,result syn rfl,clean⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
