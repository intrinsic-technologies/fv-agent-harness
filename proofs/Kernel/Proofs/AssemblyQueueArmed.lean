import Kernel.Proofs.AssemblyQueueHost
import Kernel.Proofs.AssemblyQueueRss
import Kernel.Proofs.AssemblyQueueReport
import Kernel.Proofs.QueueBootHostReply
import Kernel.Proofs.QueueBootLinkWordsBell
import Kernel.Proofs.AssemblyBootArmed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry NetRun
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

open Kernel.Proofs.Direct.EgressRun (adminCqOfBoot)

theorem txAdmin (hb : Booted pin w e b) (stages : NicExec.Queue.RssStages w e sig b) :
    Assembly.Slice.TxAdminPath w e sig b := by
  have edges : NicBar.LinkDisable.QueueEdges w e sig b :=
    ⟨fun req => req.bellTx,fun req => req.pollTx⟩
  intro i x j z armed
  apply ((RoleLoader.Budget.HostCq.commandsCq hb armed (adminCqOfBoot hb)).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ step => .nicRead step.1)).bind
  rintro u a ⟨l,d,reply,branch⟩
  rcases branch with ⟨_,down⟩ | ⟨_,attrs,ring⟩
  · have area : Inside Workspace 0x62a9e0 2 := by direct_guard []
    have now := (down.exit.frame.load (n := 16)
      (area.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans reply.tail
    exact shutdownReportTx down.caller hb down.toAdminPrefix down.cur down.mac
      down.exit.pc down.exit.sp (by rw [now]; decide)
      (down.bootCoverage hb reply.cut) down.prior
  have atAttrs := attrs.bootCoverage hb reply.cut
  apply ((attrs.adoption hb).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ step => .nicQuiet step.1)).bind
  rintro k c (bad | good)
  · have checks := NicExec.Quiet.acqSpan (w := w)
      (bad.path.map fun _ _ _ _ _ q => q.1.1) attrs.prior.dma
    have preBoot := attrs.prior.extendCoverage atAttrs
      (attrs.prior.noBuffers.coverPoll attrs.armed.polling.ready checks)
    apply ((RoleLoader.Budget.rejectionPlan hb attrs bad).history.plan.map
      (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ step => .nicGuarded step.1)).bind
    rintro _ _ ⟨path,_,caller,pre,cur,mac,pc,sp,bound,_⟩
    exact shutdownReportTx caller hb pre cur mac pc sp bound
      (bad.prior.extendCoverage preBoot
        (bad.recovering.cover (w := w) bad.prior (path.map fun _ _ _ _ _ q => q.1.1)))
      (bad.prior.through path fun q => q.1.1.commandEdge)
  obtain ⟨_,_,_,_,ret,lo,hi,pre,tables,start⟩ := RoleLoader.Budget.start hb reply attrs good
  have quiet := good.path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ step => step.1
  have adopted := ring.quiet hb quiet
  have ready := attrs.prior.extendCoverage atAttrs
    (attrs.prior.noBuffers.coverPoll attrs.armed.polling.ready (NicExec.Quiet.acqSpan quiet attrs.prior.dma))
  have boot := DmaRun.BootPoll.ofBetween start.between good.prior.admin good.prior.aenq
  apply (start.commandsCq hb pre tables ⟨adopted,ready,good.prior,.boot boot⟩ stages).bind
  rintro _ _ (⟨failed,prior,before,poll⟩ | ⟨_,_,_,cursor,post,path,bp,cq,prior⟩)
  · exact failedReportTx hb ret lo hi failed prior before poll
  · exact reportTxAfterRss edges (adminCqOfBoot hb) cq hb ret lo hi cursor post path bp prior

end Kernel.Proofs.Direct.RunGuardCold
