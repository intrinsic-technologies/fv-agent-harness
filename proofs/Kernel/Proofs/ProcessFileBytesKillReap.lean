import Kernel.Proofs.ProcessFileBytesReapFrames
import Kernel.Proofs.ProcessOutsideKill
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessSwitchBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessKill
open SlotModel.FaultDispatch (CleanupStep)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.PrepCleanup.Physical (Event CleanupEvent)
open Direct.ProcessRun (lm)
open RunGuardCold (ExitReapTick)
open ProcessOutside.Exec (ReleaseAlong actionInodes cleanupPool)
open Assembly.Slice (CheckedTick)
open Kernel.Proofs.OutsideKillUnmap.Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
  (inactiveEvents)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n t last : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr}

theorem reap (release : ReleaseAlong) (h : AtVictim w e sig b j n i ip t l d)
    (hb : Booted pin w e b) (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (fam : SlotModel.Kill.Family (traceWith e sig b j).cpu.external)
    (vc : VictimCallAt (traceWith e sig b) j i t)
    (part : Adjacent (traceWith e sig b) j last) (le : l ≤ last) :
    ∃ s u, l ≤ s ∧ s ≤ last ∧ traceWith e sig b s = u ∧
      Span e sig (CheckedTick w e sig b) l d s u ∧
      Span e sig (RunService.GuardedCpu w e sig) l d s u ∧
      Protected (traceWith e sig b) l s ∧ VictimReapedMx w e sig i ⟨t,vc.2.2.1.1⟩ l d s u := by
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
    SlotModel.Kill.stack fetch (h.victimResources hb src kv) cur
  obtain ⟨jj,c,lenJ,hiJ,relTicks,actC,visit,alive,keepR,relSpan,sub⟩ :=
    ProcessSwitch.byUser rel (fun hit => hit.control.1.1.1.1.priv.1)
      h.state h.covered le part.later
  have covC := (relTicks.traced h.state h.covered).1
  have mxRel : FxState.ValidMXCSR d.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR :=
    SlotModel.Trap.MxKeeps.span (relTicks.map fun _ _ _ _ _ tick => tick.control.mx)
  have plan := inactiveEvents (k := jj) (sig := sig) hb.2.1 visit.entry.selected
    visit.entry.pc visit.entry.sp SlotModel.Kill.stack visit.entry.regs.proc visit.entry.regs.idx
    visit.entry.paging visit.current ne
  obtain ⟨q,z,bound,hiQ,kept,actZ,out⟩ :=
    ProcessSwitch.beforeUser plan
      (fun hit => RunGuardCold.cleanupKernelEnd (.event hit.1.1)) actC covC
      visit.entry.selected.ready.core.priv hiJ part.later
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
  have covZ := (kept.traced actC covC).1
  obtain ⟨s,u,lenS,hiS,scanned,atU,cpath,rest⟩ :=
    ProcessSwitch.byUser (victimScanOccupied hb.2.1 ie)
      (fun hit => hit.physical.logged.1.1.1.priv.1) actZ covZ (Nat.le_of_lt hiQ) part.later
  have mxScan : FxState.ValidMXCSR z.cpu.MXCSR → FxState.ValidMXCSR u.cpu.MXCSR :=
    SlotModel.Trap.MxKeeps.span (scanned.map fun _ _ _ _ _ hit => hit.detail.control.mx)
  have after := (span.map (Q := ExitReapTick w e sig)
    fun _ _ _ _ _ hit => .unmap (.event hit)).trans
      (scanned.map fun _ _ _ _ _ hit => .orphan hit)
  have checked : Span e sig (CheckedTick w e sig b) l d s u :=
    (relTicks.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
      (hit.checks (b := b) hb.1).1.1.1).trans
        (after.map fun _ _ _ _ edge hit => (hit.checks (b := b) hb.1 edge).1.1.1)
  have guarded : Span e sig (RunService.GuardedCpu w e sig) l d s u :=
    (relTicks.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ hit =>
      (hit.checks (b := b) hb.1).2).trans
        (after.map fun _ _ _ _ edge hit => (hit.checks (b := b) hb.1 edge).2)
  have along : Along (traceWith e sig b) l jj := alive h.state h.covered
  have cleared : Protected (traceWith e sig b) jj q := by
    obtain ⟨_,_,steps⟩ := kept.traced actC covC
    obtain ⟨_,_,clean⟩ := tailPath.traced actC covC
    exact fun v _ k lo hi =>
      Region.ofFrames (steps k lo hi).1.2 (cleanupPool hb.1 (clean k lo hi)) v
  have scanKeep : Protected (traceWith e sig b) q s := by
    obtain ⟨_,_,steps⟩ := scanned.traced actZ covZ
    intro v _ k lo hi
    have hit := steps k lo hi
    exact Region.ofInodes (actionInodes hit.action.physical)
      (trapPool hb.1 hit.physical.logged.1.1.1) v
  refine ⟨s,u,by omega,hiS,atU,checked,guarded,
    (along.protectedRows.trans cleared (by omega)).trans scanKeep (by omega),?_⟩
  exact ⟨⟨jj,c,q,z,visit,keepR,relSpan,sub,ticks,ie,
    scanned.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ hit => hit.physical.logged,
    cpath,rest⟩,⟨jj,c,q,z,span,ie⟩,fun v => mxScan (mxClean (mxRel v))⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Kill
