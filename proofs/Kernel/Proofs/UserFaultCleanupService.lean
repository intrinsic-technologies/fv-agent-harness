import Kernel.Proofs.UserFaultCleanupValues
import Kernel.Proofs.UserMapRunService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Marked DriverWord CpuDma)
open Kernel.Proofs.Direct.UserMap (count_nat leaves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j head : Nat}
  {base b c : PlatformState} {o : StepObs} {s i : Fin 16} {a : Addr}

namespace CleanupStep

theorem live (h : CleanupStep w e sig k b c o) : Live.Tracked w e sig k b c o := by
  rcases h with ev | (step | sw)
  · exact ev.live
  · exact step.live
  · exact sw.control.live

theorem cpuDma (h : CleanupStep w e sig k b c o) : CpuDma e sig k b := by
  rcases h with ev | (step | sw)
  · exact ev.cpuDma
  · exact .trap step
  · exact .noStores sw.log sw.control.stores

theorem registerStep (h : CleanupStep w e sig k b c o) :
    EgressRun.RegisterStep e sig k b c o := by
  rcases h with ev | (step | sw)
  · exact ev.registerStep
  · exact .trap step
  · refine ⟨?_,RunService.cpu_frame sw.log ?_⟩
    · rw [sw.control.live.quiet.2.2]
      intro _ hit
      contradiction
    · rw [sw.control.stores]
      intro _ _ hit
      contradiction

theorem aperture (path : Span e sig (CleanupStep w e sig) k b j c)
    (old : FlowCert.DmaBacked b.cpu.external) : FlowCert.DmaBacked c.cpu.external :=
  path.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) old fun _ _ _ _ prev edge h =>
    RunService.replay_aperture edge h.replays prev

theorem outside (h : CleanupStep w e sig k b c o) :
    Frame (fun p => Resume.StableByte w p ∧ ¬ Trap.Workspace p)
      b.cpu.external c.cpu.external := by
  rcases h with ev | (step | sw)
  · exact ev.outside
  · exact step.outside
  · exact sw.stable.mono fun _ hp => hp.1

theorem stable (path : Span e sig (CleanupStep w e sig) k b j c) :
    Frame (fun p => Resume.StableByte w p ∧ ¬ Trap.Workspace p)
      b.cpu.external c.cpu.external :=
  path.fold (fun _ d => Frame (fun p => Resume.StableByte w p ∧ ¬ Trap.Workspace p)
    b.cpu.external d.cpu.external) (Frame.refl _) fun _ _ _ _ prev _ step => prev.trans step.outside

end CleanupStep

theorem Cleaned.driver (h : Cleaned w e s i a b c) (ha : ExitStack a) :
    Frame DriverWord b.cpu.external c.cpu.external := by
  apply h.effect.frame.mono
  intro p hp
  have := hp.range
  have := ha.lo
  have := ha.bottom
  have := (SlotInit.bounds i 3 (by decide)).1
  have := count_nat i
  refine ⟨hp.input,?_⟩
  unfold leaves Window
  omega

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
