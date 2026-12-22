import Kernel.Proofs.ProcessOutsideForkBytes
import Kernel.Proofs.UserCopyCallerCost
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family (ForkLog pauseStores pauseAvoid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def test : CopyGuard.Caller.Test := fun e sig k a =>
  ∀ d o, Edge e sig k a d o → Frame Bytes a.cpu.external d.cpu.external

abbrev Cost := CopyGuard.Caller.PlanCost test
abbrev Cost.here := @CopyGuard.Caller.PlanCost.here test
abbrev Cost.bind := @CopyGuard.Caller.PlanCost.bind test
abbrev Cost.map := @CopyGuard.Caller.PlanCost.map test
abbrev Cost.mapState := @CopyGuard.Caller.PlanCost.mapState test
abbrev Cost.weaken := @CopyGuard.Caller.PlanCost.weaken test
abbrev Cost.history := @CopyGuard.Caller.PlanCost.history test
abbrev Cost.bindVariable := @CopyGuard.Caller.bindVariable test

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a d : PlatformState} {o : StepObs} {p c : Fin 16} {K : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem ofFrame (edge : Edge e sig k a d o) (fr : Frame Bytes a.cpu.external d.cpu.external) :
    test e sig k a := by
  intro z obs other
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans other)
  exact fr

theorem logged (hw : valid w) (log : ForkLog K w e sig p c k a d o)
    (sub : ∀ q, Bytes q → K q) : test e sig k a := by
  have avoid : SlotModel.SysTransition.StoresAvoid Bytes e sig k a :=
    fun q v mem hit => log.1.2.1.2 q v mem (sub q hit)
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame log.1.1.replays avoid
  refine ofFrame log.1.1.edge (fr.trans (device_frame_on log.1.1.edge ret log.1.1.trace.dma
    (SlotModel.SysTransition.trace_bar log.1.1.trace) fun q hit => ?_))
  have := hit.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000))
  omega

theorem pause (h : SlotModel.HighCert.KernelPauseStep w e sig k a d o) :
    SlotModel.HighCert.StoresAvoid Tracked e sig k a := by
  rintro q v mem ((orig|hit)|rest)
  · exact pauseAvoid h q v mem (.inl orig)
  · have inside := pauseStores h q v mem
    rw [InterruptFrame.inside] at inside
    have := hit.bounds
    omega
  exact pauseAvoid h q v mem (.inr rest)

theorem ordinary (hw : valid w) (initial : Nat) (log : ForkLog Tracked w e sig p c k a d o) :
    SlotModel.ProcessRun.Family.FinishLog w e sig p c initial k a d o ∧ test e sig k a :=
  ⟨SlotModel.ProcessRun.Family.finishOrdinary hw initial
    (ForkLog.mono log fun _ h => trackedOld h),logged hw log fun _ h => .inl (.inr h)⟩

end Kernel.Proofs.Direct.ProcessOutside.Fork

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
copy_replay Kernel.Proofs.OutsideForkPause [
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkKT => Kernel.Proofs.Direct.ProcessOutside.Fork.Tracked,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.pauseAvoid => Kernel.Proofs.Direct.ProcessOutside.Fork.pause
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.singleStore
