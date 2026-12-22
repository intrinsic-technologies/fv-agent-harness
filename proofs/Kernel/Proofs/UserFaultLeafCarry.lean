import Kernel.Proofs.ScheduleRunParkScanTrace
import Kernel.Proofs.UserFaultLeafRestore
import Kernel.Proofs.UserFaultLeafBad
import Kernel.Proofs.UserFaultLeafTrap
import Kernel.Proofs.NetRunPendingDenialFaultTick
import Kernel.Proofs.AssemblyLeafPlan
import Kernel.Proofs.ScheduleRunParkSwitchGuard
import Kernel.Proofs.NicBarNetProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PassiveSite PassiveBytes GuardedUpdate AtCut PhysicalTick guardedUpdatePlan)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure SegCarry (H : Invariant) (T : Check) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (j : Nat) (a : PlatformState) : Prop where
  calibrated : H w e sig b j a → NetRun.Calibrated e sig b j a
  update : ∀ {k}, CoveredPrefix e sig b k →
    Span e sig T j a k (traceWith e sig b k) →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

structure TickFacts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (T : Check) : Prop where
  check : ∀ {k a c o}, valid w → Edge e sig k a c o → T k a c o →
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o
  guard : ∀ {k}, Booted pin w e b →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    NetRun.GuardedAt e sig b k (traceWith e sig b k)
  rx : ∀ {k a c o}, T k a c o → a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  accounts : ∀ {k a c o}, valid w → T k a c o → Frame ParkAccounts a.cpu.external c.cpu.external
  rows : ∀ {k a c o}, valid w → T k a c o → SlotModel.SysTransition.NoRowChange a c
  roles : ∀ {k a c o}, T k a c o → Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k cost : Nat} {T : Check} {V : Resume.Post} {v : Fin 16}

theorem TickFacts.update (facts : TickFacts w e sig b T) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (step : T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    GuardedUpdate H w e sig b k := by
  have g := facts.guard hb edge step
  have priv := (facts.check hb.1 edge step).2.priv
  have acc := facts.accounts hb.1 step
  exact ⟨⟨fun _ pc => (facts.rx step pc).elim,
      .inr (.inr ⟨NetRun.kernel_gap priv,fun _ => g.1⟩),g.2,
      (acc.mono fun _ hp => .inr (.inr hp)),(facts.rows hb.1 step).actual⟩,
    fun cal => cal.frame (Nat.le_succ k) (acc.mono fun _ hp => .inr (.inl hp)),
    fun old => old.frame (facts.roles step) (acc.mono fun _ hp => .inl hp),extra⟩

theorem SegCarry.plan (carry : SegCarry H T w e sig b k x) (facts : TickFacts w e sig b T)
    (cut : AtCut H w e sig b start k x) (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig T cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V := by
  have act := cut.actual
  subst x
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held path (fun edge step => facts.check hb.1 edge step) ?_
  intro t cov span edge step
  exact facts.update hb edge step (carry.update cov span edge step)

theorem installFacts : TickFacts w e sig b (FaultInstallStep w e sig v) where
  check hw edge step := by
    have r := FaultInstallStep.restore step
    exact ⟨(FaultTick.install (b := b) r).strong edge,(FaultTick.install (b := b) r).guarded hw⟩
  guard hb edge step := by
    rcases step with ⟨t,_⟩ | s
    · rcases t.1.1 with ⟨d,_⟩ | ⟨c,_⟩
      · exact NetRun.start_guard hb rfl edge d.instruction
      · exact parkTrapGuard hb rfl edge c
    · exact parkSwitchGuard hb rfl edge s.root.1.1.1
  rx step := FaultInstallStep.away step
  rows hw step := by
    rcases step with t | s
    · exact t.2.rows
    exact (ParkScanTick.rows (dest := some v) (.inr s) hw)
  accounts hw step := by
    rcases step with t | s
    · exact t.2.accounts
    · exact s.stable.mono fun _ hp => Inputs.stable hw (PassiveBytes.input (.inr hp))
  roles step := (SlotModel.FaultDispatch.RestoreTick.roles (FaultInstallStep.restore step)).1

theorem richFacts : TickFacts w e sig b (FaultRichTick w e sig) where
  check hw edge step := ⟨(FaultTick.rich (b := b) step.1).strong edge,(FaultTick.rich (b := b) step.1).guarded hw⟩
  guard hb edge step := parkTrapGuard hb rfl edge step.1.1.1.1
  rx step := step.2.rx
  rows _ step := step.2.rows
  accounts _ step := step.2.accounts
  roles step := (SlotModel.FaultDispatch.InstallTick.roles (SlotModel.FaultDispatch.InstallTick.ofRich step.1)).1

theorem dispatchFacts : TickFacts w e sig b (SlotModel.Trap.MxOther Registry.PC.FaultLeaf.DispatchKeep w e sig) where
  check hw edge step := ⟨(FaultTick.dispatch (b := b) (dispatchFiles step)).strong edge,
    (FaultTick.dispatch (b := b) (dispatchFiles step)).guarded hw⟩
  guard hb edge step := parkTrapGuard hb rfl edge step.1.1.1.1.1
  rx step := step.1.2.1
  rows _ step := .trap step.1.1.1.1.1
    (step.1.1.1.1.2.2.mono fun _ hp => .inl (.inl (.inr (NetRun.DenialVisit.rowFileBytes hp))))
    (step.1.2.2.imp_right fun log q v mem hp =>
      log.2 q v mem (.inl (.inl (.inr (NetRun.DenialVisit.rowFileBytes hp)))))
  accounts _ step := step.1.1.1.1.2.2.mono fun _ hp => .inl (.inr (.inr hp))
  roles step := step.1.1.1.1.2.2.mono fun _ hp => .inl (.inl (.inl (.inl (.inr hp))))

end Kernel.Proofs.Direct.RunGuardCold
