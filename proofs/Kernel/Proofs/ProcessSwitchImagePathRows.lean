import Kernel.Proofs.ProcessSwitchImagePathTransfers
import Kernel.Proofs.ProcessRingsFilesystem
import Kernel.Proofs.FamilyFilesDentsEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.SysTransition (NoRowChange PhysKeep CodeCheck trap_keep quiet_of_rows)
open NetRun.DenialVisit (Widen ProtectsRows rowFileBytes)
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.FsRun.FamilyFiles (DentsProtected)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

private theorem rows {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {k : Nat} {a c : PlatformState} {o : StepObs} (hw : valid w)
    (step : ProcessSwitch.Path.Step w e sig i k a c o) :
    Frame BootRows a.cpu.external c.cpu.external := by
  cases step with
  | pid h => exact h.files.mono fun _ hp => rowFileBytes hp
  | files _ fr => exact fr.mono fun _ hp => rowFileBytes hp
  | release h => exact h.1.1.frame.mono (ProtectsRows.keep (P := Widen ReleaseAll))
  | offset h => exact h.1.1.frame.mono (ProtectsRows.keep (P := Widen DentsProtected))
  | resolve h =>
    exact (NoRowChange.fileCopy hw h.1.1.1.1 (fun p v mem hp =>
      h.1.1.1.2.1.2 p v mem (PhysKeep.slot (.inl hp)))).frame
  | output h =>
    exact (NoRowChange.fileCopy hw h.1.1.1 (fun p v mem hp =>
      h.1.1.2.1.2 p v mem (.inl hp))).frame
  | cwd h =>
    have avoid := (CodeCheck.check (CodeCheck.dropSlot h)).1.1.1
    have fr := trap_keep (CodeCheck.control h).1 hw (fun p v mem hp =>
      avoid p v mem (.inl hp))
    exact fr.mono fun _ hp => SlotModel.SysTransition.BootRows.park hp

theorem pathCounts : PathCounts := by
  intro w e sig i r o s hw step p
  exact (quiet_of_rows (s := s) (t := r) (p := p) (rows hw step)).cnt

theorem pathBound : PathBound := pathBoundOfCounts pathCounts

end Kernel.Proofs.Direct.PipeRetry
