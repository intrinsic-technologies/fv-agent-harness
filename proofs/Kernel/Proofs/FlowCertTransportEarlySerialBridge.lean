import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.FlowCertTransportEarlySerialPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Serial
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open Kernel.Proofs.Direct.Console
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open EntryRestore.Handoff

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i n : Nat} {b₀ b : PlatformState} {Q : View → Prop} {up : Bool}

theorem followGuard (h : Position w e sig b₀ i b) (he : EnvValid c6iMetalLayout e)
    (cert : Guard n (view b) (LoaderBoundary.KeepsDirection (view b) Q))
    (keep : ∀ y, Q y → Frame BusArea b.cpu.external y.ram) :
    PlanCost e sig (ReportStep dest w e sig b₀) n i b (Followed w e sig b₀ i b Q) := by
  have steps := guarded (sig := sig) (i := i) he h.ready cert
  unfold PlanCost
  apply (steps.history.map (Q := Kept (ReportStep dest w e sig b₀))
    (fun _ _ _ _ _ q => q.relabel (.inl q.logged.1))).weaken
  rintro j c ⟨path,_,strings,ready,y,post,mt,frame⟩
  have bus := (keep y post).trans (frame.mono (bus_stable h.ready.cpu.world))
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ q => q.logged.1.1)
  obtain ⟨pos,le,silent,latch⟩ := h.through quiet ready bus
  exact ⟨⟨pos,le,silent,latch,y,post,mt,frame⟩,strings.df⟩

theorem strings (h : Plan e sig (Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b
    (Report.Complete w e sig b₀ up i b)) :
    Resume.Plan e sig (Kept (Report.Check Kernel.Proofs.selectedDestination w e sig b₀)) i b
      (fun j c => Report.Complete w e sig b₀ up i b j c ∧ StringStep b c) := by
  unfold Plan at h
  apply h.weaken
  rintro j c ⟨out,df⟩
  exact ⟨out,out.path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ step => (StringStep.reportES step).trans prev),df⟩

theorem Position.follow (h : Position w e sig b₀ i b) (he : EnvValid c6iMetalLayout e)
    (cert : DirGuard n (view b) Q)
    (keep : ∀ y, Q y → Frame BusArea b.cpu.external y.ram) :
    PlanCost e sig (ReportStep dest w e sig b₀) n i b (Followed w e sig b₀ i b Q) :=
  followGuard h he cert.direction keep

open Console.Report in
theorem Report.preserveStatus {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b₀ b : PlatformState} {i : Nat} {up : Bool} (pos : Position w e sig b₀ i b)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (path : Plan e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Returned w e sig b₀ b)) :
    Plan e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Complete w e sig b₀ up i b) := by
  unfold Plan at *
  apply (Console.Framed.Report.pathOfPlan path).weaken
  rintro j c ⟨protectedPath,out,df⟩
  have steps : Span e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b j c :=
    protectedPath.map (fun _ _ _ _ _ h => h.logged.1)
  have flag := flagFrame (out.frame.mono (fieldsKept pos.ready.cpu.world))
  exact ⟨⟨out,steps,status.through pos.atIndex pos.covered pos.ready.dma steps
    (fun _ _ _ _ _ chk => chk.barFrame) flag⟩,df⟩

end Kernel.Proofs.Direct.NetRun.Early.Serial
