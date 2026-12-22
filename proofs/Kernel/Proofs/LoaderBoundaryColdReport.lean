import Kernel.Proofs.EntryRestoreHandoffSystem
import Kernel.Proofs.EgressRunReport
import Kernel.Proofs.BootContinuationReportPlan
import Kernel.Proofs.EntryRestoreHandoffRoles
import Kernel.Proofs.NicAdminMacSlice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry LoaderBoundary
open EntryRestore.Handoff (StringReady)
open EntryRestore.Rep (Wipe)
open KeyHandoff (WipeCpu)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {model a b : PlatformState} {i k n : Nat} {r : Regs} {up : Bool} {o : StepObs} {dest : Destination}

theorem LoaderBoundary.reportCpu
    (step : Console.Report.Check dest w e sig model i a b o) :
    WipeCpu a.cpu b.cpu := by
  rcases step with (quiet | pause | ⟨_,⟨_,svc⟩,_⟩) | ⟨_,cpu⟩
  · exact .quiet quiet.1
  · exact .quiet pause.quiet
  · obtain ⟨_,issued,rfl,_⟩ := svc.issued
    exact (WipeCpu.raise a (sig i)).trans (.fixed issued.raw.fixed)
  · obtain ⟨_,issued,svc⟩ := cpu.witness.service
    exact (WipeCpu.raise a (sig i)).trans (.fixed (issued.fixed svc))

theorem LoaderBoundary.reportSpanFields
    (path : Span e sig (Console.Report.Check dest w e sig model) n a i b) :
    (UserState.System a.cpu → UserState.System b.cpu) ∧ SlotModel.DataKept a b := by
  apply EntryRestore.Handoff.wipeFields
  exact path.fold (fun _ u => WipeCpu a.cpu u.cpu) (.refl _)
    (fun _ _ _ _ pre _ step => pre.trans (reportCpu step))

namespace BootPair.Reported

variable (exit : Reported w e sig model r up k n a i b)
include exit

theorem entryFields : (UserState.System a.cpu → UserState.System b.cpu) ∧
    SlotModel.DataKept a b :=
  reportSpanFields exit.done.path

theorem entryMac (atN : traceWith e sig model n = a) (cov : CoveredPrefix e sig model n)
    (pre : NicAdmin.Mac.Continuing w e sig model n) (hist : MacLog.At w e sig model n) :
    NicAdmin.Mac.Continuing w e sig model i ∧ MacLog.At w e sig model i ∧
      ∀ l, n ≤ l → l < i → MacLog.Checks w e sig model l :=
  pre.through exit.ready.cpu.world hist cov atN exit.done.path fun step =>
    ⟨EgressRun.before_report step,EgressRun.report_empty step⟩

end BootPair.Reported
end Kernel.Proofs.Direct
