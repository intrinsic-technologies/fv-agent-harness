import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutExecRelease
import Kernel.Proofs.ProcessOutExecOrphan
import Kernel.Proofs.ProcessOutExecUnmapFollow
import Kernel.Proofs.ProcessOutSchedulePlan
import Kernel.Proofs.ProcessRunKillVictimReapMx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.KillReplay
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessKill
open SlotModel.FaultDispatch (CleanupStep)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.PrepCleanup.Physical (Event CleanupEvent)
open Direct.ProcessRun (lm)
open RunGuardCold (ExitReapTick)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option pp.structureInstances false

abbrev InactiveStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Exec.BeforeMeta (Event w e sig)

copy_replay Kernel.Proofs.OutsideKillUnmap [
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.Event =>
    Kernel.Proofs.Direct.ProcessOutside.KillReplay.InactiveStep,
  Kernel.Proofs.Registry.PC.UnmapJournal.Cert =>
    Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.Cert,
  Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_test =>
    Kernel.Proofs.ProcessOutExecUnmap.Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_test,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.selected =>
    Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec.selected,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.unmapPlan =>
    Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.OutExec.unmapPlan
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.inactiveEvents

open Kernel.Proofs.OutsideKillUnmap.Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
  (inactiveEvents)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n t : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr}

theorem reap (release : ProcRelease) (h : AtVictim w e sig b j n i ip t l d)
    (hb : Booted pin w e b) (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (fam : SlotModel.Kill.Family (traceWith e sig b j).cpu.external)
    (vc : VictimCallAt (traceWith e sig b) j i t) :
    Resume.PrefixPlan e sig (WithUpdate (ExitReapTick w e sig)) l d
      (VictimReapedMx w e sig i ⟨t,vc.2.2.1.1⟩ l d) := by
  have kv := h.killVictim fam vc
  have ne : i ≠ ⟨t,vc.2.2.1.1⟩ := kv.distinct
  have sp : d.cpu.GPR[4] = SlotModel.Kill.base + 40#64 := by
    rw [h.sp]
    decide
  have fetch : memLoad d.cpu.external (SlotModel.Kill.base + 40) 64 = 0x201e09 := by
    rw [show SlotModel.Kill.base + 40 = (0x123fed8 : Addr) by decide]
    exact h.ret
  have cur : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 := h.current
  have rel := release (k := l) (sig := sig) (ret := 0x201e09) hb.2.1
    (SlotModel.Trap.Selected.ofSlot h.selected) h.pc sp (h.arg.trans (victimAddr_entry vc.2.2.1.1))
    SlotModel.Kill.stack fetch (h.victimResources hb src kv) cur (h.resources hb src).tables
  apply (rel.history.toPrefix.map (Q := WithUpdate (ExitReapTick w e sig))
    fun _ _ _ _ _ hit => ⟨.release hit.1,hit.2⟩).bind
  rintro jj c ⟨relTicks,_,visit,keepR,relSpan,sub⟩
  have mxRel : FxState.ValidMXCSR d.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR :=
    SlotModel.Trap.MxKeeps.span (relTicks.map fun _ _ _ _ _ tick => tick.1.control.mx)
  have plan := inactiveEvents (k := jj) (sig := sig) hb.2.1 visit.entry.selected
    visit.entry.pc visit.entry.sp SlotModel.Kill.stack visit.entry.regs.proc visit.entry.regs.idx
    visit.entry.paging visit.current ne
  apply (plan.history.toPrefix.map (Q := WithUpdate (ExitReapTick w e sig))
    fun _ _ _ _ _ hit => ⟨.unmap (.event hit.1.1),metadata hit.1.2⟩).bind
  rintro q z ⟨kept,bound,out⟩
  have span := kept.map (Q := Event w e sig) fun _ _ _ _ _ tick => tick.1.1
  have tailPath := span.map (Q := CleanupStep w e sig) fun _ _ _ _ edge tick =>
    ((CleanupEvent.event tick).clean (model := d) edge).1.1
  have ticks := span.map (Q := SlotModel.FaultDispatch.PrepCleanup.Tick w e sig)
    fun _ _ _ _ edge tick => SlotModel.FaultDispatch.PrepCleanup.CleanTick.tick
      ((CleanupEvent.event tick).clean (model := d) edge)
  have mxClean : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR z.cpu.MXCSR :=
    SlotModel.Trap.MxKeeps.span (span.map fun _ _ _ _ _ tick => tick.mxKeeps)
  have bound' : jj + SlotModel.Kill.inactiveCost c.cpu.external ⟨t,vc.2.2.1.1⟩ ≤ q := by
    unfold SlotModel.FaultDispatch.cleanupCost at bound
    unfold SlotModel.Kill.inactiveCost
    rw [ite_eq_right ne,ite_eq_right ne] at bound
    omega
  have ie : SlotModel.Kill.InactiveExit w e sig l d i ⟨t,vc.2.2.1.1⟩ q z := by
    apply SlotModel.Kill.beforeScan visit.entry (SlotModel.Trap.Selected.ofSlot h.selected)
      h.signal cur visit.steps visit.bound
    refine ⟨tailPath,bound',out,out.inactive ne,out.slot.trans (ite_eq_right ne),
      (kv.frame (visit.entry.guards.mono fun _ hq => .inr hq)).frame (out.roles SlotModel.Kill.stack),
      ?_,?_⟩
    · intro addr u
      exact (out.values SlotModel.Kill.stack visit.entry.selected.image tailPath i addr u).trans
        (and_iff_right ne)
    · intro addr u hit
      exact ((out.values SlotModel.Kill.stack visit.entry.selected.image tailPath ⟨t,vc.2.2.1.1⟩
        addr u).mp hit).1 rfl
  apply ((victimScanOccupied hb.2.1 ie).history.toPrefix.map (Q := WithUpdate (ExitReapTick w e sig))
    fun _ _ _ _ _ hit =>
      ⟨.orphan hit,ScheduleProof.inodeUpdate (Exec.actionInodes hit.action.physical)⟩).weaken
  rintro s u ⟨scanned,_,cpath,rest⟩
  have mxScan : FxState.ValidMXCSR z.cpu.MXCSR → FxState.ValidMXCSR u.cpu.MXCSR :=
    SlotModel.Trap.MxKeeps.span (scanned.map fun _ _ _ _ _ hit => hit.detail.control.mx)
  exact ⟨⟨jj,c,q,z,visit,keepR,relSpan,sub,ticks,ie,
    scanned.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ hit => hit.physical.logged,
    cpath,rest⟩,⟨jj,c,q,z,span,ie⟩,fun v => mxScan (mxClean (mxRel v))⟩

end Kernel.Proofs.Direct.ProcessOutside.KillReplay
