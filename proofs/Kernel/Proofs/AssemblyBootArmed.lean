import Kernel.Proofs.AssemblyBootAdmin
import Kernel.Proofs.NicAdminMacTemplate
import Kernel.Proofs.FamilyVmRxLinkPoll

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

theorem visitAdmin (hb : Booted pin w e b) (scans : NicBar.LinkRoute.LinkSpans w e sig b) :
    Assembly.Slice.VisitAdminPath w e sig b := by
  intro i x j z armed
  apply ((RoleLoader.Budget.commands hb armed).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ step => .nicRead step.1)).bind
  rintro u a ⟨l,d,reply,branch⟩
  rcases branch with ⟨_,down⟩ | ⟨_,attrs⟩
  · have area : Inside Workspace 0x62a9e0 2 := by direct_guard []
    have now := (down.exit.frame.load (n := 16)
      (area.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans reply.tail
    exact shutdownReportVisit down.caller hb down.toAdminPrefix down.cur down.mac
      down.exit.pc down.exit.sp (by rw [now]; decide)
  apply ((attrs.adoption hb).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ step => .nicQuiet step.1)).bind
  rintro k c (bad | good)
  · apply ((RoleLoader.Budget.rejectionPlan hb attrs bad).plan.map
      (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ step => .nicGuarded step.1)).bind
    rintro _ _ ⟨caller,pre,cur,mac,pc,sp,bound,_⟩
    exact shutdownReportVisit caller hb pre cur mac pc sp bound
  obtain ⟨_,_,_,_,ret,lo,hi,pre,tables,start⟩ := RoleLoader.Budget.start hb reply attrs good
  apply (start.commandsT hb pre tables).bind
  rintro _ _ (failed | ⟨_,_,_,cursor,post,path,bp,frame⟩)
  · exact failedReportVisit hb ret lo hi failed
  · exact reportVisitAfterRss scans (good.template.frame frame) hb ret lo hi cursor post path bp

theorem linkSpansOfBoot (hb : Booted pin w e b) : NicBar.LinkRoute.LinkSpans w e sig b where
  poll := NicBar.LinkPoll.afterRssS hb.2.1 hb
  drain := NicBar.LinkDrain.planS hb.2.1

theorem visitAdminOfBoot (hb : Booted pin w e b) : Assembly.Slice.VisitAdminPath w e sig b :=
  visitAdmin hb (linkSpansOfBoot hb)

theorem physicalVisitStart :
    NetRun.DenialVisit.PhysicalStart NetRun.DenialVisit.VisitInvariant :=
  Assembly.Slice.startOfVisitPath fun hb => visitAdminOfBoot hb

end Kernel.Proofs.Direct.RunGuardCold
