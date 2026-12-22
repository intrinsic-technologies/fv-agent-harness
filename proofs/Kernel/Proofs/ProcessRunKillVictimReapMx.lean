import Kernel.Proofs.ProcessRunKillVictimReapTyped
import Kernel.Proofs.TrapMxcsrTransport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr current_iff)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c d : PlatformState} {s i : Fin 16} {a u : Addr} {o : StepObs} {start : PlatformState}

theorem Event.mxKeeps {x y : PlatformState} (h : Event w e sig k x y o) : Trap.MxKeeps k x y o := by
  cases h with
  | regular t => exact t.control.mx
  | reload r => exact .ofEq r.mxcsr

theorem ownerTestEvents (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fc5) (sp : b.cpu.GPR[4] = u) (idx : b.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (Event w e sig) (ownerCost b.cpu.external i + 2) k b
      (fun _ c => Tested w e s i u b c) := by
  have cert := Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_test (x := view b) (i := i) pc idx
  have plan := selected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables
  apply plan.weaken
  rintro _ c ⟨sc,_,data,cache,y,h,mt⟩
  obtain ⟨ip,eq,fr,cur,fp⟩ := h.actual mt u
  have regs : c.cpu.GPR = b.cpu.GPR := eq
  refine ⟨sc,⟨?_,data,cache,fr⟩,?_,ip,by rw [regs,sp],fp,cur,h.count mt⟩
  · rw [regs]
    exact .refl _ _
  · exact h.tables.trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)

theorem comparisonsEvents (h : Unmapped w e s i u start b) (he : EnvValid c6iMetalLayout e)
    (idx : start.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (Event w e sig) (ownerCost start.cpu.external i + 2) k b
      (fun _ c => Tested w e s i u b c) := by
  have saved := (h.effect.keep 15 (by decide) (by decide)).trans idx
  apply (ownerTestEvents (k := k) (sig := sig) he h.selected h.pc h.sp saved).recount
  unfold ownerCost ProcessRun.ownsFp
  rw [h.fp]

theorem finishInactive (h : Unmapped w e s i a b c)
    (active : Direct.UserMap.current b.cpu.external i ↔ s = i)
    (test : Tested w e s i a c d) (same : ¬ s = i) :
    Resume.PlanCost e sig (Event w e sig) (if s = i then 5 else 0) k d
      (fun _ f => Cleaned w e s i a b f) := by
  have pc := test.pc
  have current : Direct.UserMap.current c.cpu.external i ↔ s = i := by
    unfold Direct.UserMap.current at active ⊢
    rw [h.slot]
    exact active
  have fp := test.fp
  unfold afterOwner ownsFp at fp
  rw [h.fp] at fp
  have first := h.effect.trans test.effect
  have count := test.count.trans h.count
  have inst := h.installed.frame (test.tables.mono fun p hp => UserState.pages_area i p hp)
  rw [ite_eq_right (mt current.mp same)] at pc
  rw [ite_eq_right same]
  exact .here ⟨.selected test.selected,first,pc,test.sp,fp,
    (test.slot.trans h.slot).trans (ite_eq_right same).symm,
    test.selected.root.trans (ite_eq_right same).symm,count,inst⟩

theorem inactiveEvents (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (idx : b.cpu.GPR[15] = bump i.val)
    (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (ne : s ≠ i) :
    Resume.PlanCost e sig (Event w e sig) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c) := by
  have plan := unmapPlan (k := k) (sig := sig) he sel pc sp ha bx paging cur (fun eq => (ne eq).elim)
  exact plan.bind fun h => (comparisonsEvents h he idx).bind
    fun test => finishInactive h (current_iff cur i) test ne

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep ExitMachine)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open Kernel.Proofs.Direct.RunGuardCold (ExitReapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

def VictimReapedMx (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i v : Fin 16)
    (l : Nat) (d : PlatformState) : Resume.Post := fun s u =>
  VictimReaped w e sig i v l d s u ∧
  (∃ jj c q z, Span e sig (FaultDispatch.PrepCleanup.Physical.Event w e sig) jj c q z ∧
    Kill.InactiveExit w e sig l d i v q z) ∧
  (FxState.ValidMXCSR d.cpu.MXCSR → FxState.ValidMXCSR u.cpu.MXCSR)

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem reapMx (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (fam : Kill.Family (traceWith e sig b j).cpu.external)
    (vc : VictimCallAt (traceWith e sig b) j i t) :
    ∃ m, Resume.PlanCost e sig (ExitReapTick w e sig) m l d
      (VictimReapedMx w e sig i ⟨t,vc.2.2.1.1⟩ l d) := by
  have kv := h.killVictim fam vc
  have ne : i ≠ ⟨t,vc.2.2.1.1⟩ := kv.distinct
  have sp : d.cpu.GPR[4] = Kill.base + 40#64 := by
    rw [h.sp]
    decide
  have fetch : memLoad d.cpu.external (Kill.base + 40) 64 = 0x201e09 := by
    rw [show Kill.base + 40 = (0x123fed8 : Addr) by decide]
    exact h.ret
  have signal : d.cpu.GPR[6] = 9 := h.signal
  have cur : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 := h.current
  have rel := SlotModel.ProcessRun.releaseTrace (k := l) (sig := sig) (ret := 0x201e09) hb.2.1
    (Trap.Selected.ofSlot h.selected) h.pc sp (h.arg.trans (victimAddr_entry vc.2.2.1.1))
    Kill.stack fetch (h.victimResources hb src kv) cur
  obtain ⟨m,whole⟩ := RunGuardCold.Cost.bindVariable
    (S := VictimReapedMx w e sig i ⟨t,vc.2.2.1.1⟩ l d) (rel.history.map (Q := ExitReapTick w e sig)
    fun _ _ _ _ _ hit => .release hit) fun {jj c} post => by
      obtain ⟨relTicks,_,visit,keepR,relSpan,sub⟩ := post
      have mxRel : FxState.ValidMXCSR d.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR :=
        Trap.MxKeeps.span (relTicks.map fun _ _ _ _ _ tick => tick.control.mx)
      have plan := FaultDispatch.PrepCleanup.Physical.inactiveEvents (k := jj) (sig := sig)
        hb.2.1 visit.entry.selected visit.entry.pc visit.entry.sp Kill.stack visit.entry.regs.proc
        visit.entry.regs.idx visit.entry.paging visit.current ne
      obtain ⟨m2,whole2⟩ := RunGuardCold.Cost.bindVariable
        (S := VictimReapedMx w e sig i ⟨t,vc.2.2.1.1⟩ l d)
        (plan.history.map (Q := ExitReapTick w e sig) fun _ _ _ _ _ hit => .unmap (.event hit))
        fun {q z} cleaned => by
          obtain ⟨span,bound,out⟩ := cleaned
          have tailPath := span.map (Q := CleanupStep w e sig) fun _ _ _ _ edge tick =>
            ((FaultDispatch.PrepCleanup.Physical.CleanupEvent.event tick).clean (model := d) edge).1.1
          have ticks := span.map (Q := FaultDispatch.PrepCleanup.Tick w e sig)
            fun _ _ _ _ edge tick => FaultDispatch.PrepCleanup.CleanTick.tick
              ((FaultDispatch.PrepCleanup.Physical.CleanupEvent.event tick).clean (model := d) edge)
          have mxClean : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR z.cpu.MXCSR :=
            Trap.MxKeeps.span (span.map fun _ _ _ _ _ tick => tick.mxKeeps)
          have bound' : jj + Kill.inactiveCost c.cpu.external ⟨t,vc.2.2.1.1⟩ ≤ q := by
            have eq : FaultDispatch.cleanupCost c.cpu.external i ⟨t,vc.2.2.1.1⟩ =
                Kill.inactiveCost c.cpu.external ⟨t,vc.2.2.1.1⟩ := by
              unfold FaultDispatch.cleanupCost Kill.inactiveCost
              rw [ite_eq_right ne,ite_eq_right ne]
              all_goals first | rfl | omega
            omega
          have ie : Kill.InactiveExit w e sig l d i ⟨t,vc.2.2.1.1⟩ q z := by
            apply Kill.beforeScan visit.entry (Trap.Selected.ofSlot h.selected) signal cur
              visit.steps visit.bound
            refine ⟨tailPath,bound',out,out.inactive ne,out.slot.trans (ite_eq_right ne),
              (kv.frame (visit.entry.guards.mono fun _ hq => .inr hq)).frame (out.roles Kill.stack),
              ?_,?_⟩
            · intro addr u
              exact (out.values Kill.stack visit.entry.selected.image tailPath i addr u).trans
                (and_iff_right ne)
            · intro addr u hit
              exact ((out.values Kill.stack visit.entry.selected.image tailPath ⟨t,vc.2.2.1.1⟩
                addr u).mp hit).1 rfl
          refine ⟨_,((victimScanOccupied hb.2.1 ie).history.map (Q := ExitReapTick w e sig)
            fun _ _ _ _ _ hit => .orphan hit).weaken fun {s u} post => ?_⟩
          obtain ⟨scanned,_,cpath,rest⟩ := post
          have mxScan : FxState.ValidMXCSR z.cpu.MXCSR → FxState.ValidMXCSR u.cpu.MXCSR :=
            Trap.MxKeeps.span (scanned.map fun _ _ _ _ _ hit => hit.detail.control.mx)
          exact ⟨⟨jj,c,q,z,visit,keepR,relSpan,sub,ticks,ie,
            scanned.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ hit => hit.physical.logged,
            cpath,rest⟩,⟨jj,c,q,z,span,ie⟩,fun v => mxScan (mxClean (mxRel v))⟩
      exact ⟨_,whole2⟩
  exact ⟨_,whole⟩

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
