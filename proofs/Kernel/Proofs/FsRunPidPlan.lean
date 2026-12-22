import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.FsRunGetpid
import Kernel.Proofs.SlotModelHistoryCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History
  (Scheduled Cut getpidPlan pid)
variable {a : PlatformState} {t l : Nat}

theorem history_present (h : SlotModel.KernelChecked w e sig k a c o) :
    Present c.cpu.external := by
  rcases h with irq | ⟨_,ret⟩
  · have fr := irq.stable
    cases irq with
    | enter pause =>
      intro p hp
      rw [fr p (Inputs.stable pause.before.world hp)]
      exact pause.before.present p hp
    | leave pause => exact pause.ready.present
  · obtain ⟨_,issue,svc⟩ := ret.bus
    exact (issue.ready (ret.before.raise (sig k)) svc).present

theorem dispatch_files
    (files : FdTables (traceWith e sig b j).cpu.external)
    (balanced : Balanced (traceWith e sig b j).cpu.external)
    (ends : Ends (traceWith e sig b j).cpu.external)
    (entry : AtDispatchEntry w e sig b j i ip k a)
    (path : Span e sig (SlotModel.SysTransition.History.Step w e sig) k a l c) :
    FdTables c.cpu.external ∧ Balanced c.cpu.external ∧ Ends c.cpu.external ∧
      SameChannels (traceWith e sig b j).cpu.external c.cpu.external := by
  have frame : Frame Registry.fileBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    path.fold (fun _ x => Frame Registry.fileBytes (traceWith e sig b j).cpu.external x.cpu.external)
      (entry.frame.mono fun _ hp => (records_of_files hp).input)
      (fun _ _ _ _ fr _ step => fr.trans step.files)
  have pr := path.fold (fun _ x => Present x.cpu.external) entry.selected.ready.present
    (fun _ _ _ _ _ _ step => history_present step.request.kernel)
  exact file_fields files balanced ends frame pr

end Kernel.Proofs.Direct.FsRun
