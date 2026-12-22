import Kernel.Proofs.UserCopyCallerPollEntry

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveAccess PhysicalTick VisitInvariant
  passivePlanKeep)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {callerSlot : Fin 16} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {k j t first n : Nat} {o : StepObs} {V : Resume.Post} {T : Check}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {x : PlatformState}
  {J : Addr → UInt8 → Prop}

variable [Kernel.Proofs.NetworkConfig]

theorem pollPhysicalCaller (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Kernel.Proofs.Direct.Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : Kernel.Proofs.Direct.RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Kernel.Proofs.Direct.NetRun.Ledger w e sig b j)
    (cal : Kernel.Proofs.Direct.NetRun.Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : CopyGuard.Caller.SlotCost callerSlot e sig T n j (traceWith e sig b j) V)
    (proj : ∀ {t a c o}, T t a c o → PollTickX w e sig b J t a c o)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (access : ∀ {t}, CoveredPrefix e sig b t →
      Span e sig T j (traceWith e sig b j) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      PassiveAccess e sig b t) :
    CopyGuard.Caller.SlotCost callerSlot e sig (fun t a c o => PhysicalTick VisitInvariant w e sig b t a c o ∧ T t a c o)
      n j (traceWith e sig b j) V :=
  Resume.PlanCost.map
    (pollPhysicalPlan hb cv dev reg ledger cal held path (fun hit => proj hit.1) nic
      (fun cov span edge hit => access cov (span.map fun _ _ _ _ _ t => t.1) edge hit.1))
    fun _ _ _ _ _ hit => ⟨⟨hit.1,hit.2.1⟩,hit.2.2⟩

caller_plan [
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollFrontZeroXZ =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollFrontZeroXZChecked,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.ParkHandler.pollFrontPlanS =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.ParkHandler.pollFrontPlanSChecked,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackC.trapCodeXR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUC.trapCodeXR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackS.trapCodeSR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUS.trapCodeSR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.bind =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.bind,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.weaken =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.weaken,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.mono =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.mono,
  Kernel.Proofs.Direct.SlotModel.SysTransition.followCodeXK =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.followCallerK,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phaseTypedXZ =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.phaseGuardedXZ,
  Kernel.Proofs.Direct.SlotModel.SysTransition.pollPhysicalPlan =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.pollPhysicalCaller,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeTameX =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeUC,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeTameS =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeUS
] in Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollServiceQueue

theorem _root_.Kernel.Proofs.Direct.CopyGuard.pollServiceQueue :
    ∀ {w e sig b start u ret idle first n flag k x j a},
      Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut VisitInvariant w e sig b start j a →
      RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a →
      procWord (Schedule.roundSlot first n) x.cpu.external 14 = 30 →
      (Schedule.roundSlot first n = 0 → (30 : Addr).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig (Schedule.roundSlot first n)
        (RunGuardCold.PhysicalParkTick VisitInvariant w e sig b)) m j a
        (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
          Frame Borrow.Poll.QueueKept a.cpu.external y.cpu.external) := by
  intro w e sig b start u ret idle first n flag k x j a cut h nr blocked
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollServiceQueue cut h nr blocked

end Kernel.Proofs.Direct.SlotModel.SysTransition
