import Kernel.Proofs.RunGuardPhysicalEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open NetRun (GuardedAt guarded_store kernel_guard visit_guard)
open NetRun.DenialVisit (PassiveSite PassiveBytes rowFileBytes)
open SlotModel.SysTransition (RowsAt NoRowChange)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y g : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

theorem restoreReloadGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = x)
    (edge : Edge e sig k x y o) (wr : UserMap.ReloadWrite w e sig k x y o) :
    GuardedAt e sig b k x := by
  obtain ⟨ready,s,arg,root⟩ := wr.source
  let z := raiseSignal (sig k) x
  have ipZ : z.cpu.RIP = 0x2074ec := (congrArg View.pc (view_raise (sig k) x)).trans wr.pc
  have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s :=
    (congrArg (fun v : View => v.regs[7]) (view_raise (sig k) x)).trans arg
  have rootZ := (SlotModel.Kept.raise x (sig k)).root.trans root
  have issue := UserMap.reload_issue (ready.raise (sig k)) wr.clear ipZ argZ rootZ
  apply guarded_store hb atK edge issue.uniform (wr.frame.mono fun _ hp => hp.1)
  intro p v hit
  rw [wr.log] at hit
  contradiction

theorem restoreCleanupGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = x)
    (edge : Edge e sig k x y o) (h : CleanupEvent w e sig k x y o) :
    GuardedAt e sig b k x := by
  cases h with
  | event t =>
    cases t with
    | regular step => exact parkTrapGuard hb atK edge step.control.1.1.1.1
    | reload wr => exact restoreReloadGuard hb atK edge wr
  | switch t => exact parkSwitchGuard hb atK edge t.root.1.1.1
  | clear t => exact parkTrapGuard hb atK edge t.detail.control.1.1.1.1

theorem ReturnLog.Saved.guard {f : Addr} (h : ReturnLog.Saved PassiveBytes w e sig i f k x y o)
    (hb : Booted pin w e b) (atK : traceWith e sig b k = x) (edge : Edge e sig k x y o) :
    GuardedAt e sig b k x := by
  rcases h with t | ⟨tag,fin⟩
  · exact kernel_guard hb atK edge t.kernel
  cases tag.1.1 with
  | pause p => exact kernel_guard hb atK edge (.inl p)
  | sysret _ q =>
    apply guarded_store hb atK edge (SysTransition.uniform_sysret q.cpu q.ready q.pc)
      (fin.stable.mono fun _ hp => hp.1)
    intro p v hit
    rw [q.bus.stores] at hit
    contradiction

theorem ReclaimEvent.guard (h : ReclaimEvent w e sig i k x y o)
    (hb : Booted pin w e b) (atK : traceWith e sig b k = x) (edge : Edge e sig k x y o) :
    GuardedAt e sig b k x := by
  cases h with
  | journal t => exact kernel_guard hb atK edge t.kernel
  | release t => exact parkTrapGuard hb atK edge t.control.1.1.1.1
  | unmap t => exact restoreCleanupGuard hb atK edge t
  | orphan t => exact kernel_guard hb atK edge t.detail.kernel

theorem TrapReapEvent.guard (h : TrapReapEvent w e sig g i k x y o)
    (hb : Booted pin w e b) (atK : traceWith e sig b k = x) (edge : Edge e sig k x y o) :
    GuardedAt e sig b k x := by
  cases h with
  | release t => exact parkTrapGuard hb atK edge t.control.1.1.1.1
  | unmap t => exact restoreCleanupGuard hb atK edge t
  | orphan t => exact parkTrapGuard hb atK edge t.detail.control.1.1.1.1
  | pop t => exact parkTrapGuard hb atK edge t.control.1.1.1.1
  | scan t => exact parkSwitchGuard hb atK edge t.root.1.1.1

theorem RankedTick.guard (h : RankedTick w e sig k x y o)
    (hb : Booted pin w e b) (atK : traceWith e sig b k = x) (edge : Edge e sig k x y o) :
    GuardedAt e sig b k x := by
  cases h with
  | saved t => exact t.guard hb atK edge
  | fresh t => exact visit_guard (i := 0) hb atK edge (.inr t.record.1.1)
  | reclaim t => exact t.guard hb atK edge
  | scan t => exact kernel_guard hb atK edge t.kernel
  | retry t => exact parkSwitchGuard hb atK edge t.root.1.1.1
  | @install owner t => exact visit_guard (i := owner) hb atK edge (.inl t.1.1.1)

theorem RankedTick.rx (h : RankedTick w e sig k x y o) :
    x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases h with
  | saved t | fresh t => exact t.elim (fun j => j.rx) (fun f => f.2.rx)
  | reclaim t => exact t.rx
  | scan t => exact t.rx
  | retry t => exact t.rx
  | install t => exact t.2.rx

theorem ScanLog.KernelTick.rows {P : Addr → Prop} (t : ScanLog.KernelTick P w e sig k x y o)
    (keep : ∀ q, BootRows q → P q) : NoRowChange x y :=
  .kernel t.kernel (t.frame.mono keep)
    (t.stores.imp_right fun log q v mem row => log.2 q v mem (keep q row))

theorem ScanLog.TrapTick.rows {P : Addr → Prop} (t : ScanLog.TrapTick P w e sig k x y o)
    (keep : ∀ q, BootRows q → P q) : NoRowChange x y :=
  .trap t.control.1.1.1.1 (t.control.1.1.1.2.2.mono keep)
    (t.stores.imp_right fun log q v mem row => log.2 q v mem (keep q row))

theorem cleanupRows (hw : valid w) (h : CleanupEvent w e sig k x y o) : NoRowChange x y := by
  cases h with
  | event t =>
    cases t with
    | regular step => exact step.rows fun _ hp => .inl (.inl (.inr (rowFileBytes hp)))
    | reload wr =>
      refine ⟨wr.frame.mono (fun _ hp => Inputs.stable hw (ScanLog.input (ScanLog.row hp))),?_⟩
      intro _ pc _ _
      rw [wr.pc] at pc
      exact absurd pc (by decide)
  | switch t =>
    have scan : ParkScanTick w e sig none k x y o := .inr t
    exact scan.rows hw
  | clear t => exact t.detail.rows fun _ hp => .inl (.inr (rowFileBytes hp))

theorem ReclaimEvent.rows (h : ReclaimEvent w e sig i k
    (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) (hw : valid w) :
    RowsAt e sig b k := by
  cases h with
  | journal t => exact (t.rows fun _ hp => .inl (.inr (rowFileBytes hp))).actual
  | release t => exact t.rows b rfl rfl
  | unmap t => exact (cleanupRows hw t).actual
  | orphan t => exact (t.detail.rows fun _ hp => .inl (rowFileBytes hp)).actual

theorem TrapReapEvent.rows (h : TrapReapEvent w e sig g i k
    (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) (hw : valid w) :
    RowsAt e sig b k := by
  cases h with
  | release t => exact t.rows b rfl rfl
  | unmap t => exact (cleanupRows hw t).actual
  | orphan t => exact (t.detail.rows fun _ hp => .inl (rowFileBytes hp)).actual
  | pop t => exact (t.rows fun _ hp => .inl (.inr (rowFileBytes hp))).actual
  | scan t => exact (t.rows hw).actual

theorem RankedTick.rows (h : RankedTick w e sig k
    (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) (hw : valid w) :
    RowsAt e sig b k := by
  cases h with
  | saved t | fresh t =>
    rcases t with j | ⟨_,fin⟩
    · exact (j.rows fun _ hp => .inl (.inr (rowFileBytes hp))).actual
    refine RowsAt.frame (fin.stable.mono fun _ hp => Inputs.stable hw (ScanLog.input (ScanLog.row hp))) ?_
    rintro _ ⟨_,pc,_⟩
    rcases fin.site with loc | loc <;> rw [loc] at pc <;> exact absurd pc (by decide)
  | reclaim t => exact t.rows hw
  | scan t => exact (t.rows fun _ hp => ScanLog.row hp).actual
  | retry t => exact (t.rows hw).actual
  | install t => exact t.2.rows.actual

theorem RestoreFrame.site (fr : RestoreFrame (traceWith e sig b k) (traceWith e sig b (k+1)))
    (rx : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (guard : GuardedAt e sig b k (traceWith e sig b k)) (rows : RowsAt e sig b k) : PassiveSite e sig b k :=
  ⟨fun _ pc => (rx pc).elim,.inr (.inr ⟨NetRun.kernel_gap priv,fun _ => guard.1⟩),guard.2,
    (fr.accounts.mono fun _ hp => .inr (.inr hp)),rows⟩

theorem TrapReapEvent.site (h : TrapReapEvent w e sig g i k
    (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveSite e sig b k :=
  (h.frame hb.1).site h.rx (h.checks (b := b) hb.1 edge).2.priv (h.guard hb rfl edge) (h.rows hb.1)

theorem RankedTick.site (h : RankedTick w e sig k
    (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveSite e sig b k :=
  (h.frame hb.1).site h.rx (h.checks (b := b) hb.1 hb.2.1 edge).2.priv (h.guard hb rfl edge) (h.rows hb.1)

end Kernel.Proofs.Direct.RunGuardCold
