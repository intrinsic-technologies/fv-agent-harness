import Kernel.Proofs.RunGuardPhysicalRank
import Kernel.Proofs.RunGuardPhysicalFaultDecision
import Kernel.Proofs.ScheduleRunParkInstallPhysical
import Kernel.Proofs.AssemblyVisitInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PassiveBytes Widen)
open Assembly.Slice (StrongTick)
open SlotModel.FaultDispatch.RolesCut (ScanRole)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y g : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

structure RestoreFrame (x y : PlatformState) : Prop where
  accounts : Frame ParkAccounts x.cpu.external y.cpu.external
  action : ScanRole x y
  skip : Registry.PC.skip x

omit [Kernel.Proofs.NetworkConfig] in
theorem RestoreFrame.passive (fr : Frame PassiveBytes x.cpu.external y.cpu.external)
    (skip : Registry.PC.skip x) : RestoreFrame x y :=
  ⟨fr.mono fun _ hp => .inr hp,.inl (fr.mono fun _ hp => .inl (.inr hp)),skip⟩

theorem RestoreFrame.pid {s : TraceStates} (h : RestoreFrame (s k) (s (k+1)))
    (roles : ProcessRun.Roles s k) (parents : ProcessParent.Step s k)
    (old : NetRun.PidRun s k) : NetRun.PidRun s (k+1) :=
  old.kept (h.action.step roles) (h.accounts.mono fun _ hp => .inl hp) h.action.shrinks parents

omit [Kernel.Proofs.NetworkConfig] in
theorem RestoreFrame.scan (fr : Frame ScanLog.kept x.cpu.external y.cpu.external)
    (skip : Registry.PC.skip x) : RestoreFrame x y :=
  ⟨fr.mono fun _ hp => hp.elim ScanLog.counter (fun h => h.elim ScanLog.clock
    (fun q => q.elim ScanLog.budget ScanLog.admin)),.inl (fr.mono fun _ hp => .inl (.inl hp)),skip⟩

theorem RestoreFrame.trap {P : Addr → Prop}
    (h : ScanLog.TrapTick (Widen P) w e sig k x y o) : RestoreFrame x y :=
  .passive (h.control.1.1.1.2.2.mono fun _ hp => .inr hp) h.control.2

theorem RestoreFrame.unmap (hw : valid w) (h : CleanupEvent w e sig k x y o) :
    RestoreFrame x y := by
  have fr := h.frame hw
  refine ⟨fr.mono fun _ hp => .inr hp,.inl (fr.mono fun _ hp => .inl (.inl hp)),?_⟩
  cases h with
  | event t =>
    cases t with
    | regular step => exact step.control.2
    | reload wr => unfold Registry.PC.skip; rw [wr.pc]; decide
  | switch t => exact t.root.2
  | clear t => exact t.detail.control.2

theorem ReclaimEvent.frame (h : ReclaimEvent w e sig i k x y o) (hw : valid w) :
    RestoreFrame x y := by
  cases h with
  | journal t => exact .passive (t.frame.mono fun _ hp => .inr hp) t.skip
  | release t => exact .trap t.toTrapTick
  | unmap t => exact .unmap hw t
  | orphan t => exact ⟨t.detail.frame.mono fun _ hp => .inr (.inr hp),t.action.roles,t.detail.skip⟩

theorem TrapReapEvent.frame (h : TrapReapEvent w e sig g i k x y o) (hw : valid w) :
    RestoreFrame x y := by
  cases h with
  | release t => exact .trap t.toTrapTick
  | unmap t => exact .unmap hw t
  | orphan t => exact ⟨t.detail.control.1.1.1.2.2.mono fun _ hp => .inr (.inr hp),
      t.action.roles,t.detail.control.2⟩
  | pop t => exact .trap t
  | scan t => exact .scan (t.frame hw) t.root.2

theorem RankedTick.frame (h : RankedTick w e sig k x y o) (hw : valid w) :
    RestoreFrame x y := by
  cases h with
  | saved t | fresh t =>
    rcases t with j | ⟨tag,fin⟩
    · exact .passive (j.frame.mono fun _ hp => .inr hp) j.skip
    exact .passive (fin.stable.mono fun _ hp => Inputs.stable hw hp.input) tag.2
  | reclaim t => exact t.frame hw
  | scan t => exact .scan t.frame t.skip
  | retry t => exact .scan (t.frame hw) t.root.2
  | install t => exact ⟨t.2.accounts,.inl t.1.1.2.roles,t.1.2⟩

theorem TrapReapEvent.checks (h : TrapReapEvent w e sig g i k x y o)
    (hw : valid w) (edge : Edge e sig k x y o) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o := by
  have t := FaultTick.reject (b := b) (h.toTick edge)
  exact ⟨t.strong edge,t.guarded hw⟩

theorem ReclaimEvent.checks (h : ReclaimEvent w e sig i k x y o)
    (hw : valid w) (edge : Edge e sig k x y o) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o := by
  cases h with
  | journal t => exact t.checks hw
  | release t => exact t.toTrapTick.checks hw
  | unmap t => exact ⟨cleanEdges (t.clean edge),cleanGuarded hw (t.clean (model := b) edge)⟩
  | orphan t => exact t.detail.checks hw

theorem RankedTick.checks (h : RankedTick w e sig k x y o)
    (hw : valid w) (env : EnvValid c6iMetalLayout e) (edge : Edge e sig k x y o) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o := by
  cases h with
  | saved t => exact ⟨NicAdmin.Mac.strongExit (t.record hw),(t.record hw).guarded hw⟩
  | fresh t => exact ⟨parkFreshChecks t.record,.recordedFresh hw t.record⟩
  | reclaim t => exact t.checks hw edge
  | scan t => exact t.checks hw
  | retry t => exact parkScanChecks hw t.root
  | install t => exact t.checks hw env edge

end Kernel.Proofs.Direct.RunGuardCold
