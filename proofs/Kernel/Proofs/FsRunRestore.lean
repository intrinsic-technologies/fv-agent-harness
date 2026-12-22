import Kernel.Proofs.FsRunLaunch
import Kernel.Proofs.FsRunFileFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.Schedule (Popped Restored flagsRam)
open Kernel.Proofs.Direct.Schedule.UserReturn (Entered)
open Kernel.Proofs.Direct.SlotModel.SysTransition (FastResult)

variable {ret : Addr} {a : PlatformState} {x y v : View}

theorem resume_files (files : FdTables x.ram) (balanced : Balanced x.ram) (ends : Ends x.ram)
    (hw : valid w) (h : FastResult w b i ret x c) :
    FdTables c.cpu.external ∧ Balanced c.cpu.external ∧ Ends c.cpu.external ∧
      SameChannels x.ram c.cpu.external := by
  obtain ⟨_,_,_,_,out⟩ := h.last
  exact file_tables files balanced ends (TableBytes.resumed hw h) out.present

end Kernel.Proofs.Direct.FsRun
