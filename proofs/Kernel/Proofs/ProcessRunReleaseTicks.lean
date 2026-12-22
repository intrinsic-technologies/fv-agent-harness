import Kernel.Proofs.ProcessRunActiveExit
import Kernel.Proofs.UserFaultCleanupTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources CleanupStep ControlledCleanup
  followSelected)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {s i : Fin 16} {base b : PlatformState} {a ret : Addr}

theorem releaseControlled (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200f70) (sp : b.cpu.GPR[4] = a+40#64)
    (arg : b.cpu.GPR[7] = entryAddr i) (ha : ExitStack a)
    (fetch : memLoad b.cpu.external (a+40) 64 = ret) (r : Resources i b.cpu.external) :
    Resume.PlanCost e sig (ControlledCleanup w e sig) (releaseCost (view b) i a) k b
      (fun _ c => AtCleanup w e s i a ret b c) := by
  have cert := exit_release (x := view b) pc sp arg ha fetch r
  have plan := followSelected (k := k) (sig := sig) sel he (.ofSlot cert) (.refl _)
    fun _ h => h.tables ha
  apply (plan.map (Q := ControlledCleanup w e sig) fun _ _ _ _ _ h => ControlledCleanup.trap h).weaken
  rintro _ c ⟨sc,keep,data,cache,y,h,mt⟩
  exact AtCleanup.of_match sc keep data cache ha r.paging h mt.ordinary

theorem releaseTicks (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200f70) (sp : b.cpu.GPR[4] = a+40#64)
    (arg : b.cpu.GPR[7] = entryAddr i) (ha : ExitStack a)
    (fetch : memLoad b.cpu.external (a+40) 64 = ret) (r : Resources i b.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig base) (releaseCost (view b) i a) k b
      (fun j c => Span e sig (CleanupStep w e sig) k b j c ∧ AtCleanup w e s i a ret b c) :=
  ControlledCleanup.ticks (releaseControlled he sel pc sp arg ha fetch r)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
