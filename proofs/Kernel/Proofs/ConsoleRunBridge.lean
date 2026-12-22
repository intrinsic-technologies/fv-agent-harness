import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunDirection
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.ConsoleRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Framed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i n : Nat} {b₀ b : PlatformState} {Q : View → Prop} {up : Bool}

theorem followGuard (h : Position w e sig b₀ i b) (he : EnvValid c6iMetalLayout e)
    (cert : PC.Guard n (view b) (LoaderBoundary.KeepsDirection (view b) Q))
    (keep : ∀ y, Q y → Frame BusArea b.cpu.external y.ram) :
    PlanCost e sig (ReportStep dest w e sig b₀) n i b (Followed w e sig b₀ i b Q) := by
  have steps := StringStep.guarded (sig := sig) (i := i) he h.ready cert
  unfold PlanCost
  apply (steps.history.map (Q := PC.protect (ReportStep dest w e sig b₀))
    (fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)).weaken
  rintro j c ⟨path,_,strings,ready,y,post,mt,frame⟩
  have bus := (keep y post).trans (frame.mono (bus_stable h.ready.cpu.world))
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ q => q.1.1)
  obtain ⟨pos,le,silent,latch⟩ := h.through quiet ready bus
  exact ⟨⟨pos,le,silent,latch,y,post,mt,frame⟩,strings.df⟩

theorem strings (h : Plan e sig (Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b
    (Report.Complete w e sig b₀ up i b)) :
    Resume.Plan e sig (PC.protect (Report.Check Kernel.Proofs.selectedDestination w e sig b₀)) i b
      (fun j c => Report.Complete w e sig b₀ up i b j c ∧ StringStep b c) := by
  unfold Plan at h
  apply h.weaken
  rintro j c ⟨out,df⟩
  exact ⟨out,out.path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ step => (StringStep.reportES step).trans prev),df⟩

end Kernel.Proofs.Direct.Console.Framed
