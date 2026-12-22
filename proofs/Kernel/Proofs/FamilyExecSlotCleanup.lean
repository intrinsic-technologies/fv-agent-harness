import Kernel.Proofs.FamilyExecCommitReplay
import Kernel.Proofs.RunGuardPhysicalReleasePlan
import Kernel.Proofs.RunGuardPhysicalCleanupPlan
import Kernel.Proofs.RunGuardPhysicalGuard
import Kernel.Proofs.RunGuardPhysicalLast
import Kernel.Proofs.AssemblyPhysicalSeek
import Kernel.Proofs.AssemblyFreeRole

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.FsRecovery.Close (UsedAt)
open NetRun.DenialVisit (Widen PassiveEffects VisitInvariant)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j l : Nat} {ip : Addr} {o : StepObs}

def ExecCleanupTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (f : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  RunGuardCold.ScanLog.LiveTrapTick
      (Widen (SlotModel.FsRecovery.Close.ReleaseP (UsedAt (releasedRam (view f) i 0x123fe70))))
      w e sig k c d o ∨
    CleanupEvent w e sig k c d o

namespace ExecCleanupTickS

theorem old (h : ExecCleanupTickS w e sig f i k c d o) (edge : Edge e sig k c d o) :
    ExecCleanupTick w e sig b f i k c d o :=
  h.elim (fun t => .inl t.toTrapTick.avoid) fun t => .inr (t.clean edge)

theorem checks (h : ExecCleanupTickS w e sig f i k c d o) (hw : valid w) (edge : Edge e sig k c d o) :
    StrongTick w e sig b k c d o ∧ RunService.GuardedCpu w e sig k c d o := by
  refine ⟨(h.old (b := b) edge).strong,?_⟩
  rcases h with t | t
  · exact RunService.GuardedCpu.cleanup hw (.trap t.toTrapTick.avoid.1.1.1)
      (RunService.FlagSkip.ofBefore t.toTrapTick.avoid.1.2.2)
  · exact RunGuardCold.cleanGuarded hw (t.clean (model := b) edge)

theorem frame (h : ExecCleanupTickS w e sig f i k c d o) (hw : valid w) :
    RunGuardCold.RestoreFrame c d :=
  h.elim (fun t => .trap t.toTrapTick) fun t => .unmap hw t

theorem roles (h : ExecCleanupTickS w e sig f i k c d o) (hw : valid w) :
    Frame Direct.ProcessRun.RoleBytes c.cpu.external d.cpu.external :=
  h.elim (fun t => t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))
    fun t => (t.frame hw).mono fun _ hp => .inl (.inl hp)

theorem rx (h : ExecCleanupTickS w e sig f i k c d o) : c.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc :=
  h.elim (fun t => t.rx) fun t => t.rx

theorem kernelEnd (h : ExecCleanupTickS w e sig f i k c d o) : d.cpu.CPL = 0 :=
  h.elim (fun t => t.control.1.1.1.1.priv.2) fun t => RunGuardCold.cleanupKernelEnd t

theorem guard (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : ExecCleanupTickS w e sig f i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    NetRun.GuardedAt e sig b k (traceWith e sig b k) :=
  h.elim (fun t => RunGuardCold.parkTrapGuard hb rfl edge t.control.1.1.1.1)
    fun t => RunGuardCold.restoreCleanupGuard hb rfl edge t

theorem visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecCleanupTickS w e sig f i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  obtain ⟨strong,cpu⟩ := hit.checks (b := b) hb.1 edge
  have fr := hit.frame hb.1
  have roles := hit.roles hb.1
  have counter := fr.accounts.mono (Q := Window 0x20d1f4 4) fun _ hp => .inl hp
  have clock := fr.accounts.mono (Q := SlotModel.NanoTime.Sys.clockBytes) fun _ hp => .inr (.inl hp)
  have rows : SlotModel.SysTransition.RowsAt e sig b k :=
    hit.elim (fun t => t.rows b rfl rfl) fun t => (RunGuardCold.cleanupRows hb.1 t).actual
  refine ⟨fr.site hit.rx cpu.priv (hit.guard hb edge) rows,clock,roles,counter,fun h => ?_⟩
  refine VisitInvariant.afterRoles hb edge cpu strong.1.2 hit.kernelEnd
    (fun fam => fam.frame roles counter) (fun parked => .inl ?_) clock h
  intro t eq
  exact parked t ((SlotModel.Kill.role_words roles t).1.trans eq)

end ExecCleanupTickS

theorem ExecFailed.cleanupPlanS (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecCleanupTickS w e sig f i)
      (releaseCost (view f) i 0x123fe70 + cleanupCost f.cpu.external i i) l f
      (ExecOrphan w e sig i l f) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have he := here.boot.2.1
  have rel := Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace (k := l) (sig := sig)
    (ad := 0x123fe70) (ret := 0x201c48) he (Trap.Selected.ofSlot v.selected)
    v.start.pc v.start.sp v.start.arg execExitStack v.start.ret
    (v.faultResourcesFrom cut) (v.currentFrom cut)
  refine (rel.map (Q := ExecCleanupTickS w e sig f i) fun _ _ _ _ _ h =>
    .inl h).bind (m := cleanupCost f.cpu.external i i) ?_
  rintro u c ⟨visit,retains,span,sub⟩
  have clean := SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace (k := l) (sig := sig) visit he
    execExitStack v.selected.image (visit.entry.cr3.trans (v.rootFrom cut))
  apply (clean.map (Q := ExecCleanupTickS w e sig f i) fun _ _ _ _ _ h => .inr h).weaken
  rintro t z ⟨path,ticks,time,out⟩
  exact ⟨path,out,u,c,visit,retains,span,sub,ticks,time⟩

theorem ExecCleanupTickS.origin {t : Nat} {z : PlatformState} (hw : valid w)
    (path : Span e sig (ExecCleanupTickS w e sig f i) l c t z)
    (origin : NetRun.DenialVisit.ServiceOrigin w e sig b l c) :
    NetRun.DenialVisit.ServiceOrigin w e sig b t z := by
  obtain ⟨q,y,dev,reg,cv,span⟩ := origin
  exact ⟨q,y,dev,reg,cv,span.trans (path.map fun _ _ _ _ edge s => (s.checks (b := b) hw edge).2)⟩

theorem ExecCleanupTickS.rolesSpan {t : Nat} {z : PlatformState} (hw : valid w)
    (path : Span e sig (ExecCleanupTickS w e sig f i) l c t z)
    (actual : traceWith e sig b l = c) (cv : CoveredPrefix e sig b l)
    (roles : Direct.ProcessRun.Roles (traceWith e sig b) l) :
    Direct.ProcessRun.Roles (traceWith e sig b) t := by
  refine SlotModel.FaultDispatch.RolesCut.through (SlotModel.FaultDispatch.RolesCut.span_le path) ?_ roles
  intro s lo hi current
  have fr := ExecCleanupTickS.frame ((path.traced actual cv).2.2 s lo hi) hw
  exact ⟨fr.action.step current,fr.skip⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
