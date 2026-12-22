import Kernel.Proofs.SysTransitionPidCommons
import Kernel.Proofs.RunServiceGuard
import Kernel.Proofs.SlotModelNetwork

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j n k : Nat} {b c d : PlatformState} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem PidStep.guarded (s : PidStep w e sig k c d o) (hw : valid w) :
    RunService.GuardedCpu w e sig k c d o := by
  refine ⟨.dispatch s.dispatch,?_,s.beforeStore.cpu,s.beforeStore.skip.flag⟩
  rcases s.dispatch with debug | ordinary
  · exact RunService.physicalNic hw debug
  · exact .kernel hw ordinary

theorem PidStep.present (s : PidStep w e sig k c d o) (old : Direct.Present c.cpu.external) :
    Direct.Present d.cpu.external := by
  rcases s.dispatch with debug | ordinary
  · intro p hp
    rw [debug.passage.inputs p hp]
    exact old p hp
  · exact Direct.FsRun.history_present ordinary

theorem IssuedCall.callerTables (h : IssuedCall w e sig b j i n ip)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i) :
    UserRun.TableFrame b (traceWith e sig b (j+1)) := by
  have hw := h.call.landed.world
  refine src.system.tables.trans ?_
  rw [h.call.result]
  exact (callFrame hw src.cpu.conditions.precise e (sig j) n ip).1.mono
    fun _ hp hit => hp.off_nic hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)

theorem IssuedCall.pidFiles (h : IssuedCall w e sig b j i n ip)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k c) :
    KernelObjects.FdPipe.FdTables c.cpu.external ∧ Direct.FsRun.Balanced c.cpu.external ∧
    Direct.FsRun.Ends c.cpu.external ∧
    Direct.FsRun.SameChannels (traceWith e sig b j).cpu.external c.cpu.external := by
  have files := path.fold
    (fun _ a => Frame Registry.fileBytes (traceWith e sig b j).cpu.external a.cpu.external)
    (h.call.frame.mono fun _ hp => (Direct.FsRun.records_of_files hp).input)
    (fun _ _ _ _ prev _ s => prev.trans s.files)
  have pr := path.fold (fun _ a => Direct.Present a.cpu.external) h.call.landed.present
    (fun _ _ _ _ prev _ s => s.present prev)
  exact Direct.FsRun.file_fields src.system.files src.system.balanced src.system.ends files pr

end Kernel.Proofs.Direct.SlotModel.SysTransition
