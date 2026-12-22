import Kernel.Proofs.RunServiceCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y z u f : PlatformState} {l t n m : Nat} {i : Fin 16} {a ret : Addr}

namespace SlotModel.ProcessRun
open RunService (DriverWord)

theorem OrphanEntry.driverAt (ha : FaultDispatch.ExitStack a) (h : OrphanEntry w e i a ret y z) :
    Frame DriverWord y.cpu.external z.cpu.external := by
  obtain ⟨_,r,clean⟩ := h.cleanup
  obtain ⟨_,run,mt⟩ := r.release
  refine Frame.trans ?_ (clean.driver ha)
  refine Frame.trans ((run.frame ha).mono ?_) (mt.mem.mono fun _ hp => hp.input)
  intro p hp
  have := hp.range
  have := ha.lo
  have := ha.hi
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  try simp only [BitVec.reduceToNat]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

end SlotModel.ProcessRun

namespace Assembly.Device
open RunService (Registration GuardedCpu DriverWord FlagSkip)
open SlotModel (KernelChecked)
open SlotModel.FaultDispatch (CleanupStep ExitStack)

theorem exitCleanup {code : BitVec 32} (dev : Device w e sig b l y) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b l) (reg : Registration e sig b l y) (ha : ExitStack a)
    (path : Span e sig (fun r p q obs => CleanupStep w e sig r p q obs ∧
      FlagSkip e sig r p q obs) l y t z)
    (entry : SlotModel.ProcessRun.OrphanEntry w e i a ret y z)
    (scan : Span e sig (fun r p q obs => KernelChecked w e sig r p q obs ∧
      FlagSkip e sig r p q obs) t z n u)
    (mem : Frame Direct.Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code)
      u.cpu.external)
    (tail : Span e sig (fun r p q obs => KernelChecked w e sig r p q obs ∧
      FlagSkip e sig r p q obs) n u m f)
    (fr : Frame Direct.Inputs u.cpu.external f.cpu.external) :
    Device w e sig b m f ∧ Registration e sig b m f := by
  have hw := hb.1
  have outer : Span e sig (GuardedCpu w e sig) l y m f :=
    (path.map fun _ _ _ _ _ hit => GuardedCpu.cleanup hw hit.1 hit.2).trans
      ((scan.map fun _ _ _ _ _ hit => GuardedCpu.checked hw hit.1 hit.2).trans
        (tail.map fun _ _ _ _ _ hit => GuardedCpu.checked hw hit.1 hit.2))
  exact dev.guarded hb cov outer
    ((entry.driverAt ha).trans (SlotModel.ProcessRun.scanDriver mem fr)) reg

end Assembly.Device
end Kernel.Proofs.Direct
