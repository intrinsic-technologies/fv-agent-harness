import Kernel.Proofs.ProcessOutsideRescan
import Kernel.Proofs.ProcessFilePoolExitAlong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Rejection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly.Slice (CheckedTick)
open SlotModel.FaultDispatch (CleanupStep Resources ExitStack)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick)
open SlotModel.SysTransition (BadStart)
open UserMap (cr3Addr)
open ProcessSwitch (beforeUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g : PlatformState} {l t : Nat} {i : Fin 16}

open ProcessOutside.ScheduleProof (PositionSpan PositionBytes)
open ProcessOutside.ScheduleProof.Reject (cleanPositions positionSpan)
open ProcessOutside.Release.Live (ExitRelease Put)
open ProcessOutside.Exec (CleanupMeta releaseAlong)
open SlotModel (ReleaseVisit)
open Direct.ProcessRun (lm entryAddr)
open SlotModel.FsRecovery.Close (Retains UsedAt ReleaseP)
open SlotModel.ProcessRun (releasedRam releaseCost)
open NetRun.DenialVisit (Widen)

private theorem atRelease (release : ExitRelease) (put : Put) :
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b : PlatformState} {s i : Fin 16} {ad ret : Addr},
    EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200f70 → b.cpu.GPR[4] = ad+40#64 → b.cpu.GPR[7] = entryAddr i →
    ExitStack ad → memLoad b.cpu.external (ad+40) 64 = ret → Resources i b.cpu.external →
    ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32 →
    Resume.PlanCost e sig (RunGuardCold.ScanLog.TrapTick
      (Widen (ReleaseP (UsedAt (releasedRam (view b) i ad)))) w e sig)
      (releaseCost (view b) i ad) k b
      (fun j c => ReleaseVisit w e sig s i ad ret k b j c ∧
        (∀ {start}, traceWith e sig start k = b → CoveredPrefix e sig start k →
          (i ≠ 1 → ReleasePath (traceWith e sig start) k j) ∧ ProcessOutside.Release.Along (traceWith e sig start) k j) ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (SlotModel.FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q) := by
  intro w e sig k b s i ad ret he sel pc sp arg ha fetch r cur
  by_cases peer : i ≠ 1
  · apply (releasePathAlong (k := k) (sig := sig) release put peer he sel pc sp arg ha fetch r cur).weaken
    rintro j c ⟨visit,kept,rest⟩
    refine ⟨visit,?_,rest⟩
    intro start actual cov
    exact ⟨fun _ => (kept actual cov).1,(kept actual cov).2⟩
  apply (releaseAlong (k := k) (sig := sig) release put he sel pc sp arg ha fetch r cur).weaken
  rintro j c ⟨visit,kept,rest⟩
  exact ⟨visit,fun actual cov => ⟨fun ne => (peer ne).elim,kept actual cov⟩,rest⟩

theorem completed (release : ExitRelease) (put : Put) (cleanup : CleanupMeta)
    (hb : Booted pin w e b) (exit : BadStart i (view f) (view g))
    (sel : SlotModel.Trap.Selected w e i g) (res : Resources i g.cpu.external)
    (field : memLoad g.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i)
    (actual : traceWith e sig b l = g) (cov : CoveredPrefix e sig b l)
    (le : l ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    let s := traceWith e sig b
    ∃ j m z, l ≤ j ∧ j ≤ m ∧ m < t ∧ s m = z ∧
      Span e sig (CheckedTick w e sig b) l g m z ∧ TrapSweep w e sig i l g m z ∧
      SlotModel.ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l (s l) j (s j) ∧
      (i ≠ 1 → ReleasePath s l j) ∧ ProcessOutside.Release.Along s l j ∧ PositionSpan s j m := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have plan := atRelease (k := l) (sig := sig) (ad := 0x123ff00) (ret := 0x200dc1) release put
    hb.2.1 sel exit.pc exit.sp exit.proc stack exit.ret res exit.current
  obtain ⟨j,c,lo,jt,head,atC,visit,along,kept,span,used⟩ :=
    beforeUser plan (fun hit => hit.control.1.1.1.1.priv.2) actual cov sel.ready.core.priv le user
  have covered := (head.traced actual cov).1
  have h := visit.entry
  have reset := cleanup (k := j) (sig := sig) hb.2.1 h.selected h.pc h.sp stack h.regs.proc
    h.regs.idx h.paging visit.current (fun _ => h.cr3.trans field)
  obtain ⟨m,z,len,mt,tail,atZ,out⟩ := beforeUser (reset.recount h.cost)
    (fun hit => cleanupKernelEnd hit.1.1) atC covered h.selected.ready.core.priv (Nat.le_of_lt jt) user
  have clean := tail.map (Q := CleanTick w e sig b) fun _ _ _ _ edge hit => hit.1.1.clean edge
  have body := clean.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => hit.1.1
  have checked := head.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
    (ReclaimTick.release (g := g) (b := b) (i := i) hit.avoid).checked
  have frames := tail.map (Q := fun _ a d _ => Frame PositionBytes a.cpu.external d.cpu.external)
    fun _ _ _ _ edge hit => cleanPositions hb.1 edge hit
  refine ⟨j,m,z,by omega,by omega,mt,atZ,
    checked.trans (clean.map fun _ _ _ _ _ hit => hit.1.2),
    ⟨⟨j,c,visit,lo,kept,span,used,clean.map (fun _ _ _ _ _ hit => CleanTick.tick hit),len⟩,
      visit.steps.trans body,h.active stack sel.image visit.steps body out⟩,
    ?_,(along actual cov).1,(along actual cov).2,positionSpan frames atC covered (fun hit => hit)⟩
  rw [actual,atC]
  exact visit

end Kernel.Proofs.Direct.ProcessFilePool.Rejection
