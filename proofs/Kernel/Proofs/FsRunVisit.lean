import Kernel.Proofs.FsRecoverySlice
import Kernel.Proofs.FsRunLaunch
import Kernel.Proofs.SlotModelHistorySchedule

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

open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (Scheduled pid)
open Kernel.Proofs.Direct.SlotModel.SysTransition (FastResult)
open Kernel.Proofs.Direct.SlotModel.Schedule (Popped Restored flagsRam)
open Kernel.Proofs.Direct.Schedule.UserReturn (Entered)
variable {a h : PlatformState} {l t : Nat} {u : Fin 16} {x y : View}
  {ret target : Addr}

theorem TableBytes.getpid
    (q : Scheduled w e sig b j i ip k a 202 (pid (traceWith e sig b) j i) l c)
    (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fee0 104 p ∧ ¬ Window 0x20d1f0 4 p ∧
      ¬ Window 0x20d1f8 4 p ∧ ¬ FxState.Save.region i p) c.cpu.external d.cpu.external) :
    Frame TableBytes (traceWith e sig b j).cpu.external d.cpu.external :=
  (TableBytes.queued q.queued).trans (SlotModel.FsRecovery.Slice.switch_fields (i := i) fr)

omit [Kernel.Proofs.NetworkConfig] in
theorem RuntimeTables.fresh_return (inv : RuntimeTables w h.cpu.external)
    (fr : Frame TableBytes h.cpu.external d.cpu.external)
    (restore : Restored u ret (view d) x) (pop : Popped (flagsRam x.ram) y)
    (out : Entered u y target sp z) (cpu : UserRun.AtUser w sig t u z) :
    RuntimeTables w z.cpu.external ∧ SameChannels h.cpu.external z.cpu.external := by
  have kept := (fr.trans (TableBytes.popped restore pop)).trans
    (out.frame.mono fun _ hp => hp.records.input)
  exact ⟨inv.of_present kept cpu.conditions.present,TableBytes.channels kept⟩

end Kernel.Proofs.Direct.FsRun
