import Harness.Proofs.ProcessTransportTraceRetry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open _root_.Harness.Proofs.Headline.Transport (Reach)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ProtectedEncoder : Prop :=
  ∀ {s : Slot.CPU} {d : Nat} {vs : List CoreTransfer.Word} {cfg : FilterConfig}
    {stamp : JobChannel.Network.TCP.Stamp} {bs : JobChannel.Bytes},
    Launch.Machine.Frame s 0x3f4 (d+19) vs →
    GlobalAccess s → SendRoute s cfg → StampAt s stamp → SendArgs s stamp bs →
    Launch.Machine.srcEnd + 152 ≤ (stackPtr s).toNat →
    ∃ u, TxFrame s u 0x6d6 d vs (JobChannel.Network.TCP.packet cfg stamp bs) ∧
      SendTrace.Track (stackPtr s).toNat s u ∧ TxProgress s u cfg

theorem traceSendOfEncoderDepth (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (encoder : ProtectedEncoder) : TraceSendSegmentDepth := by
  intro r k i t d j s vs cfg z act stamp bs run ki it before reach frame access route
    fields args seg limit safe target room
  obtain ⟨a,ready,path,built⟩ := encoder (d := d) frame access route fields args room
  have pathRun := SendTrace.follow advanceSteps quiet run ki it before path
    (by rw [frame.rip]; decide) (by rw [ready.frame.rip]; decide)
  have done := SendTrace.Runs.bind pathRun fun m im mt _ atLoop =>
    SendTrace.retryThrough advanceSteps quiet run (Nat.le_trans ki im) mt atLoop ready built
      limit safe target room
  refine SendTrace.Runs.finish done ?_
  rintro l il ⟨u,ok,last,result⟩ clean depth above
  refine ⟨SendTrace.returnLater before last il result.sp,u,ok,last,?_,result,clean,depth,above⟩
  cases ok with
  | false => exact reach
  | true => exact Reach.next act reach seg.enabled

theorem traceSendOfEncoder (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (encoder : ProtectedEncoder) : TraceSendSegment :=
  TraceSendSegmentDepth.forget (traceSendOfEncoderDepth advanceSteps quiet encoder)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
