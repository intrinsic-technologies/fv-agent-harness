import Kernel.Proofs.RunGuardPhysicalReapCarry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.FaultDispatch.RolesCut (through span_le)
open SlotModel.FsRecovery.Close (ReleaseP)
open NetRun.DenialVisit (AtCut PhysicalTick VisitInvariant Widen guardedUpdatePlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

inductive ExitReapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  | release {U : Fin 4 → Prop} :
      ScanLog.LiveTrapTick (Widen (ReleaseP U)) w e sig k x y o → ExitReapTick w e sig k x y o
  | unmap : CleanupEvent w e sig k x y o → ExitReapTick w e sig k x y o
  | orphan : Occupied.SafeTrapTick w e sig k x y o → ExitReapTick w e sig k x y o
  | kernel : Occupied.SafeKernelTick w e sig k x y o → ExitReapTick w e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {k j n start : Nat} {o : StepObs} {V : Resume.Post}

theorem ExitReapTick.checks (s : ExitReapTick w e sig k x y o) (hw : valid w)
    (edge : Edge e sig k x y o) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o := by
  cases s with
  | release t => exact t.toTrapTick.checks hw
  | unmap t => exact ⟨cleanEdges (t.clean edge),cleanGuarded hw (t.clean (model := b) edge)⟩
  | orphan t => exact t.detail.checks hw
  | kernel t => exact t.detail.checks hw

theorem ExitReapTick.frame (s : ExitReapTick w e sig k x y o) (hw : valid w) :
    RestoreFrame x y := by
  cases s with
  | release t => exact .trap t.toTrapTick
  | unmap t => exact .unmap hw t
  | orphan t => exact ⟨t.detail.control.1.1.1.2.2.mono fun _ hp => .inr (.inr hp),
      t.action.physical.roles,t.detail.control.2⟩
  | kernel t => exact ⟨t.detail.frame.mono fun _ hp => .inr (.inr hp),
      t.action.physical.roles,t.detail.skip⟩

theorem ExitReapTick.guard (s : ExitReapTick w e sig k x y o)
    (hb : Booted pin w e b) (actual : traceWith e sig b k = x) (edge : Edge e sig k x y o) :
    x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧ NetRun.GuardedAt e sig b k x := by
  cases s with
  | release t => exact ⟨t.rx,parkTrapGuard hb actual edge t.control.1.1.1.1⟩
  | unmap t => exact ⟨t.rx,restoreCleanupGuard hb actual edge t⟩
  | orphan t => exact ⟨t.detail.rx,parkTrapGuard hb actual edge t.detail.control.1.1.1.1⟩
  | kernel t => exact ⟨t.detail.rx,NetRun.kernel_guard hb actual edge t.detail.kernel⟩

theorem ExitReapTick.kernelEnd (s : ExitReapTick w e sig k x y o) : y.cpu.CPL = 0 := by
  cases s with
  | release t => exact t.control.1.1.1.1.priv.2
  | unmap t => exact cleanupKernelEnd t
  | orphan t => exact t.detail.control.1.1.1.1.priv.2
  | kernel t => exact t.detail.kernel.priv.2

theorem ExitReapTick.parents (s : ExitReapTick w e sig k x y o) (hw : valid w) :
    ProcessParent.Safe e sig k x y := by
  cases s with
  | release t => exact ProcessParent.Safe.frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))
  | unmap t => exact ProcessParent.Safe.frame ((t.frame hw).mono fun _ hp => .inl (.inl hp))
  | orphan t => exact t.parents
  | kernel t => exact t.parents

theorem ExitReapTick.family (s : ExitReapTick w e sig k x y o) (hw : valid w)
    (old : SlotModel.Kill.Family x.cpu.external) : SlotModel.Kill.Family y.cpu.external := by
  have pid := (s.frame hw).accounts.mono (Q := Window 0x20d1f4 4) fun _ hp => .inl hp
  cases s with
  | release t => exact old.frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp))) pid
  | unmap t => exact old.frame ((t.frame hw).mono fun _ hp => .inl (.inl hp)) pid
  | orphan t => exact restoreOrphanFamily t.action.physical pid (t.action.zombieBefore t.parents) old
  | kernel t => exact restoreOrphanFamily t.action.physical pid (t.action.zombieBefore t.parents) old

theorem ExitReapTick.roles (path : Span e sig (ExitReapTick w e sig) j a k x)
    (hw : valid w) (actual : traceWith e sig b j = a) (cv : CoveredPrefix e sig b j)
    (roles : ProcessRun.Roles (traceWith e sig b) j) :
    ProcessRun.Roles (traceWith e sig b) k := by
  refine through (span_le path) ?_ roles
  intro t lo hi current
  have fr := ((path.traced actual cv).2.2 t lo hi).frame hw
  exact ⟨fr.action.step current,fr.skip⟩

end Kernel.Proofs.Direct.RunGuardCold
