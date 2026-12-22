import Harness.Proofs.ProcessTransportConnectJournalSpec
import Harness.Proofs.ProcessTransportConnectJournalSetup
import Harness.Proofs.ProcessTransportConnectJournalPaths
import Harness.Proofs.Guarantees.AuthorizeSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (setupAppend arrival_iff)
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem configureJournal (tx : JournalSendSegment)
    (poll : ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig},
      Horizon r k t → Simulates r k t → ViewAt r k t → Dispatches r k t →
        Poll.JournalOpeningCall r k t cfg) : ConfigureNetworkJournal := by
  intro r start k n t z s nic
  dsimp only
  intro h p view forms _ret atS room src socket idle
  rcases h.configureSetup p view forms atS room src socket with
    done|⟨i,a,lo,here,saved,atA,live,high,data,network⟩
  · exact .inl done
  obtain ⟨c,u,entry⟩ := connectEntry atA live high data
  obtain ⟨move,call⟩ := entry.edges atA
  rcases here.serviceStep p view forms move (by rw [entry.before.rip]; decide) with
    done|⟨j,lt,before⟩
  · exact .inl done
  rcases before.serviceStepLast p view forms call (by rw [entry.call.rip]; decide) with
    done|⟨l,more,arrived,hit,_⟩
  · exact .inl done
  have user := (arrival_iff.mp (hit 0x2a3 entry.call.rip)).1
  have link : JournalLinked start r k l t { Harness.Spec.Deployment.destination.filter with nicMac := nic }
      (netConnect z z.seed) u :=
    arrived.model (Reach.next (.connect z.seed) arrived.reach idle)
  have run : Simulates r k t := p.simulates view forms
  have dispatch : Dispatches r k t := p.dispatches view
  rcases link.netConnectPath (prior := z.seed) p run view dispatch tx
      (poll p run view dispatch) entry.stack.frame entry.stack.high idle entry.data with
    done|⟨m,v,z',seed,hi,last,_,res,same⟩
  · exact .inl done
  obtain ⟨after,state⟩ := entry.resume res.back
  obtain ⟨streams,pending⟩ := same.openStreams idle res.active
  refine .inr ⟨m,v,z',by omega,last,saved.join after,state,streams,pending,res.status,?_⟩
  intro ok
  have connected := arrived.toBoundary.observedConnect (a := k+i) last.toBoundary
    (by omega) (by omega) user (res.returned ok) entry res.back ok
  exact setupAppend network connected (by omega) (by omega)

theorem finishCloseJournal (tx : JournalSendSegment)
    (poll : ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig},
      Horizon r k t → Simulates r k t → ViewAt r k t → Dispatches r k t →
        Poll.JournalOnlineCall r k t cfg) : FinishCloseJournal := by
  intro r start k n t d cfg z s vs h p view forms atS live room wait
  obtain ⟨u,entry⟩ := closeEntry atS live room wait
  have step := ServiceStep.ofStep atS.here (op1873 atS.wide)
    ⟨atS.rip,atS.bank.room⟩ (pinned1873 atS.wide) entry.call.step
    (pos := by change 0 < 5; decide) (flow := by rw [entry.call.rip]; decide)
  rcases h.serviceStep p view forms step (by rw [entry.call.rip]; decide) with
    done|⟨i,lt,link⟩
  · exact .inl done
  have run : Simulates r k t := p.simulates view forms
  have dispatch : Dispatches r k t := p.dispatches view
  rcases link.netClosePath p run view dispatch tx (poll p run view dispatch)
      entry.stack.frame entry.stack.high entry.wait with done|⟨m,v,z',hi,last,_,res⟩
  · exact .inl done
  exact .inr ⟨m,v,z',by omega,last,res.data,res.idle,res.streams,res.pending,
    entry.resume atS res.back⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
