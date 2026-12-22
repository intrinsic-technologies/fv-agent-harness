import Kernel.Proofs.ProcessSwitchRestore
import Kernel.Proofs.ProcessSwitchIret
import Kernel.Proofs.RunGuardPhysicalReclaimOccupied
import Kernel.Proofs.RunGuardPhysicalLast
import Kernel.Proofs.ScheduleRunQueueReloadReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ReturnLog (TransferVisit TransferFrame)
open Registry.PC.ReturnJournal (Extra)
open SlotModel.SysTransition (ExitRecord FastResult CanResume procWord)
open SlotModel.Schedule (FreshStep)
open SlotModel.FaultDispatch (SavedStep)
open Assembly.Slice (PeerFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i v : Fin 16} {k l j q t : Nat}
  {ip sp ret result : Addr}

theorem rejected (p : ParkLanding w e sig b i ret k x)
    (answer : AnswerRestore w e sig b i ret k x) (bad : ¬ CanResume i x.cpu.external)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d, k < d ∧ d < l ∧ ¬ Transport.live ProcessRun.lm (traceWith e sig b d) i := by
  obtain ⟨cost,pos,plan⟩ := answer.reclaimOccupied p.resources bad
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨d,c,lo,hi,_,actual,out⟩ := beforeUser plan (fun h => h.1.kernelEnd)
    atX cov p.selected.ready.core.priv le user
  refine ⟨d,by omega,hi,?_⟩
  rw [actual]
  exact fun live => ((out.pick.survivors i).mp live).1 rfl

theorem savedLanding (p : AnswerRestore w e sig b i ret k x) (ok : CanResume i x.cpu.external)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k + 153 ≤ d ∧ d ≤ l ∧ traceWith e sig b d = c ∧
      Span e sig (ExitRecord w e sig i (procWord i x.cpu.external 19)) k x d c ∧
      FastResult w x i ret (view x) c ∧ UserRun.AtUser w sig d i c ∧ FetchClear c := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert := Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload p.start ok
  have plan := (ReturnLog.savedPlan (P := Extra) p (fun _ hp => hp.input)
    (ReturnLog.ofFiltered cert)).map (Q := ExitRecord w e sig i (procWord i x.cpu.external 19))
    fun _ _ _ _ _ tick => ReturnLog.Saved.record p.boot.1 tick
  obtain ⟨d,c,lo,hi,path,actual,out,cpu⟩ := byUser plan
    (fun tick => (tick.guarded p.boot.1).priv) atX cov le user
  have steps := path.map (Q := SavedStep w e sig i (procWord i x.cpu.external 19))
    fun _ _ _ _ _ tick => .inr (.inr tick)
  exact ⟨d,c,lo,hi,actual,path,out,cpu,
    savedClear steps p.selected.ready.core.priv cpu.ready.slot.user.cpl⟩

theorem Waiting.land (s : Waiting w e sig b j i ip result 1 q x)
    (p : ParkLanding w e sig b i ret k x) (lo : j ≤ k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ∃ c, Returned w e sig b j i ip result l c ∧ Frames i x c ∧
      Frame (UserState.Reads i) (traceWith e sig b q).cpu.external c.cpu.external ∧
      FastResult w x i ret (view x) c ∧ FetchClear c := by
  have answer := p.saved ⟨s.saved.mode,_,_,s.saved.words⟩
  have user := (ProcessBoundary.visit p.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  have ok : CanResume i x.cpu.external := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,lower,upper,dead⟩ := rejected p answer bad hi user
    exact dead (nextLive p.boot cov next d (by omega) (by omega))
  obtain ⟨d,c,lower,upper,atC,path,out,cpu,clear⟩ := savedLanding answer ok hi user
  have eq : d = l := by
    apply (Nat.eq_or_lt_of_le upper).resolve_right
    intro early
    apply next.away d (by omega) early
    unfold ProcessView.User
    rw [(ProcessBoundary.replay (sig := sig) p.boot).state (cov.mono upper),atC]
    exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
  subst d
  obtain ⟨cv,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨returned,fr⟩ := s.saved.fast p.boot.1 atX cv path out cpu
  exact ⟨c,returned,fr,s.reads.trans (fr.reads i),out,clear⟩

theorem freshLanding (p : ParkLanding w e sig b i ret k x)
    (ctx : RoleLoader.Context x.cpu.external i ip sp) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k + 157 ≤ d ∧ d ≤ l ∧ traceWith e sig b d = c ∧
      TransferVisit w e sig i ret ip sp k x d c ∧ UserRun.AtUser w sig d i c ∧
      ∀ v, v ≠ i → PeerFrame v x.cpu.external c.cpu.external := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert : Registry.PC.ReturnJournal.Cert 156 (view x) (TransferFrame i ret ip sp (view x)) := by
    have r := p.start
    rcases p.allowed with rfl | rfl
    · exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return (x := view x)
        r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
    exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return (x := view x)
      r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
  have plan := (ReturnLog.freshPlan (k := k) (sig := sig) (P := Extra) p.boot.2.1 p.selected
    p.ordinary lo (fun _ hp => hp.input) (ReturnLog.ofFiltered cert)).map
      (Q := Schedule.Logged e sig (FreshStep w e sig)) fun _ _ _ _ _ tick => ReturnLog.Fresh.record tick
  obtain ⟨d,c,lower,upper,path,atC,out⟩ := byUser plan
    (fun tick => (RunService.GuardedCpu.recordedFresh p.boot.1 tick).priv) atX cov le user
  refine ⟨d,c,lower,upper,atC,out,?_⟩
  rcases p.allowed with rfl | rfl
  · exact ⟨(p.firstArrival ctx path out).2.user.cpu,fun _ ne => freshFrame out (Ne.symm ne)⟩
  exact ⟨(p.restarted.restartArrival ctx path out).2.user.cpu,fun _ ne => restartFrame out (Ne.symm ne)⟩

theorem WaitingFresh.land (s : WaitingFresh i ip sp a x)
    (p : ParkLanding w e sig b i ret k x) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (start : j ≤ k) (le : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (away : ProcessView.Away (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (user : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) l i) :
    let c := Kernel.Spec.Execution.traceWith e sig b l
    FreshReturn i ip sp c ∧ ProcessView.Unchanged i a c ∧ FreshFlags c ∧ FetchClear c := by
  have usr := (ProcessBoundary.visit p.boot cov user).2.user.cpu.ready.slot.user.cpl
  obtain ⟨d,c,lower,upper,atC,out,cpu,_⟩ := freshLanding p s.context lo hi le usr
  have sim := ProcessBoundary.replay (sig := sig) p.boot
  have eq : d = l := by
    apply (Nat.eq_or_lt_of_le upper).resolve_right
    intro early
    apply away d (by omega) early
    unfold ProcessView.User
    rw [sim.state (cov.mono upper),atC]
    exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
  subst d
  obtain ⟨cv,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have focus : UserState.Focus i a.cpu.external :=
    (p.selected.image.focus i).frame fun r hp => (s.reads r hp).symm
  obtain ⟨fresh,unchanged,_⟩ := s.arrived focus p.boot.1 (.inl out)
  dsimp only
  rw [sim.state cov,atC]
  exact ⟨fresh,unchanged,s.transferState p.boot.2.1 lo hi atX cv out⟩

end Kernel.Proofs.Direct.ProcessSwitch
