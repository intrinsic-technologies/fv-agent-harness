import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.UserFaultRegistration
import Kernel.Proofs.UserFaultCleanupService
import Kernel.Proofs.UserFaultAfterScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c d : PlatformState} {k l n m : Nat} {o : StepObs} {i : Fin 16} {a ret : Addr}

namespace RunService
open SlotModel.FaultDispatch (CleanupStep)

def FlagSkip (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x _ _ => ∀ (f : Fin 4) (v : UInt8), (MacLog.flagAddr f, v) ∉ storesAt e (raiseSignal (sig k) x)

omit [Kernel.Proofs.NetworkConfig] in
theorem FlagSkip.ofBefore (h : RunMac.BeforeStore e (raiseSignal (sig k) x)) :
    FlagSkip e sig k x y o :=
  h.skip.flag

theorem cleanupNic (hw : valid w) (s : CleanupStep w e sig k x y o) :
    EgressRun.NicFrame w e sig k x := by
  have log := s.replays
  rcases s with ev | (step | sw)
  · cases ev with
    | kernel h => exact .kernel hw h
    | trap h => exact .trap hw h
    | write h => exact .empty log h.log
  · exact .trap hw step
  · exact .empty log sw.control.stores

theorem GuardedCpu.cleanup (hw : valid w) (s : CleanupStep w e sig k x y o)
    (skip : FlagSkip e sig k x y o) : GuardedCpu w e sig k x y o :=
  ⟨s.quietCpu,cleanupNic hw s,s.replays,skip⟩

theorem GuardedCpu.checked (hw : valid w) (s : SlotModel.KernelChecked w e sig k x y o)
    (skip : FlagSkip e sig k x y o) : GuardedCpu w e sig k x y o :=
  ⟨.kernel s,.kernel hw s,s.replays,skip⟩

theorem GuardedCpu.protectedTrap (hw : valid w)
    (s : SlotModel.Trap.ProtectedStep w e sig k x y o) : GuardedCpu w e sig k x y o :=
  ⟨CleanupStep.quietCpu (CleanupStep.trap s.1),.trap hw s.1,s.1.replays,s.2.1.skip.flag⟩

end RunService

namespace SlotModel.ProcessRun
open RunService (DriverWord)

theorem OrphanEntry.driver {w : InitialWorld} {e : PlatformEnv} {y z : PlatformState}
    {i : Fin 16} {ret : Addr} (h : OrphanEntry w e i 0x123ff00 ret y z) :
    Frame DriverWord y.cpu.external z.cpu.external := by
  have ha : FaultDispatch.ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  obtain ⟨_,r,clean⟩ := h.cleanup
  obtain ⟨_,run,mt⟩ := r.release
  refine Frame.trans ?_ (clean.driver ha)
  refine Frame.trans ((run.frame ha).mono ?_) (mt.mem.mono fun _ hp => hp.input)
  intro p hp
  have := hp.range
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  simp only [BitVec.reduceToNat]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scanDriver {z u d : PlatformState} {i : Fin 16} {code : BitVec 32}
    (mem : Frame Direct.Inputs (Orphan.result z.cpu.external i code) u.cpu.external)
    (pop : Frame Direct.Inputs u.cpu.external d.cpu.external) :
    Frame DriverWord z.cpu.external d.cpu.external := by
  refine Frame.trans ((Orphan.result_fixed z.cpu.external i code).mono ?_)
    ((mem.mono fun _ hp => hp.input).trans (pop.mono fun _ hp => hp.input))
  intro p hp
  have := hp.range
  unfold Orphan.fixed Window
  exact ⟨fun _ => by omega,by omega⟩

end SlotModel.ProcessRun

namespace Assembly.Device
open RunService (Registration GuardedCpu DriverWord FlagSkip)
open SlotModel (KernelChecked)
open SlotModel.FaultDispatch (CleanupStep AtOrphan AfterScan)

theorem rejectCleanup {t : Nat} {u : PlatformState} {code : BitVec 32} (a : Device w e sig b k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k) (reg : Registration e sig b k x)
    (exit : Span e sig (fun r p q obs => KernelChecked w e sig r p q obs ∧
      FlagSkip e sig r p q obs) k x l y)
    (exitFrame : Frame DriverWord x.cpu.external y.cpu.external)
    (path : Span e sig (fun r p q obs => CleanupStep w e sig r p q obs ∧
      FlagSkip e sig r p q obs) l y t z)
    (entry : SlotModel.ProcessRun.OrphanEntry w e i 0x123ff00 ret y z)
    (scan : Span e sig (fun r p q obs => KernelChecked w e sig r p q obs ∧
      FlagSkip e sig r p q obs) t z n u)
    (tail : Span e sig (fun r p q obs => KernelChecked w e sig r p q obs ∧
      FlagSkip e sig r p q obs) n u m d)
    (mem : Frame Direct.Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code)
      u.cpu.external)
    (pop : Frame Direct.Inputs u.cpu.external d.cpu.external) :
    Device w e sig b m d ∧ Registration e sig b m d := by
  have hw := hb.1
  have outer : Span e sig (GuardedCpu w e sig) k x m d :=
    (exit.map fun _ _ _ _ _ hit => GuardedCpu.checked hw hit.1 hit.2).trans
      ((path.map fun _ _ _ _ _ hit => GuardedCpu.cleanup hw hit.1 hit.2).trans
        ((scan.map fun _ _ _ _ _ hit => GuardedCpu.checked hw hit.1 hit.2).trans
          (tail.map fun _ _ _ _ _ hit => GuardedCpu.checked hw hit.1 hit.2)))
  exact a.guarded hb cov outer
    (exitFrame.trans (entry.driver.trans (SlotModel.ProcessRun.scanDriver mem pop))) reg

end Assembly.Device
end Kernel.Proofs.Direct
