import Kernel.Proofs.RunServiceVisit
import Kernel.Proofs.ScheduleRunVisitRecord
import Kernel.Proofs.DmaRunDualIret

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (FreshVisit VisitStep Visit ChangeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h : Nat} {i : Fin 16} {ip sp : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardedCpu.offlineSpan (path : Span e sig (GuardedCpu w e sig) k x j y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (off : Tx.nicOffline KernelLinkMap.pinned x) :
    Tx.nicOffline KernelLinkMap.pinned y := by
  refine (path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Tx.nicOffline KernelLinkMap.pinned z) ⟨dma,off⟩ ?_).2
  rintro _ _ _ _ ⟨cfg,down⟩ edge step
  exact ⟨by rw [edge.timing.2.2.1,cfg],step.offline edge cfg down⟩

theorem fresh_frame (hw : valid w) (out : FreshVisit w e sig i ip sp k x j y) :
    Frame DriverWord x.cpu.external y.cpu.external := by
  obtain ⟨_,z,_,_,_,_,restore,pop,mt,_,entry,_⟩ := out
  have before : Frame DriverWord x.cpu.external z.cpu.external :=
    DmaRun.Dual.popped_frame (x := x) (y := z) (.refl _) restore pop mt
  exact before.trans (entry.stable.mono fun _ hp => Inputs.stable hw (DriverWord.input hp))

theorem visit_frame (hw : valid w) (out : Visit w e sig i ip sp k x j y) :
    Frame DriverWord x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,switched,_,entered⟩ := out
  exact (switched.frame.mono fun _ hp => ChangeBytes.driver i hp).trans (fresh_frame hw entered)

end Kernel.Proofs.Direct.RunService
