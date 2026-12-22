import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.ProcessSwitchIret

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k l : Nat} {i : Fin 16} {ip sp : Addr}

def KernelVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (v : Fin 16) : Prop :=
  PhysicalEntry LiveQueueVisits w e sig b j v ∧
    ((∃ n u, IssuedCall w e sig b j v n u) ∨
      UserRun.AtTrap w sig (j+1) v (traceWith e sig b (j+1)))

theorem peerVisits {P : PlatformState → Prop} {R : Prop}
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (lt : k < l) (start : (traceWith e sig b k).cpu.CPL = 3)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (away : ∀ j, k ≤ j → j < l → ¬ ProcessView.User (traceWith e sig b) j i)
    (initial : P (traceWith e sig b k))
    (peer : ∀ {x y j d v}, P x → Assembly.User w e sig b j x v →
      Span e sig (UserRun.UserEdge w e sig b v) j x d y → i ≠ v → P y)
    (kernel : ∀ {j v}, k ≤ j → j < l → i ≠ v → KernelVisit w e sig b j v →
      P (traceWith e sig b (j+1)) →
      R ∨ ∃ d, j < d ∧ d < l ∧ (traceWith e sig b d).cpu.CPL = 3 ∧
        P (traceWith e sig b d)) : R := by
  suffices ∀ fuel j, l ≤ j + fuel → k ≤ j → j < l →
      (traceWith e sig b j).cpu.CPL = 3 → P (traceWith e sig b j) → R from
    this l k (by omega) (Nat.le_refl _) lt start initial
  intro fuel
  induction fuel with
  | zero => intro j limit _ before; omega
  | succ fuel ih =>
    intro j limit lower before user pending
    have pre := cov.mono (Nat.le_of_lt before)
    have land := ProcessBoundary.family.work.physical.user boot pre user
    rcases land.hit with ⟨p,v,src⟩ | ⟨priv,_,_⟩
    · have ne : i ≠ v := by
        intro same
        subst v
        exact away j lower before ⟨user,src.user.cpu.ready.slot.active⟩
      have step : UserRun.Step w e sig b j (traceWith e sig b j) v :=
        (src.user.cpu.stepCases p src.user.system.tables).elim id
          ((src.decodeStack p).mpr (familyDecode p src))
      rcases step.outcome with gap | ⟨y,o,tr⟩
      · exact (cov j before gap).elim
      obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
      subst y o
      have log := tr.userEdge p step.checked src.user.system.device.boundary
      have one := peer pending src.user (.snoc (.zero _ _) tr.edge log) ne
      have finish (path : KernelVisit w e sig b j v) : R := by
        rcases kernel lower before ne path one with done | ⟨d,lo,hi,again,keep⟩
        · exact done
        exact ih d (by omega) (by omega) hi again keep
      have again {d : Nat} (lo : j < d) (hi : d ≤ l)
          (cpu : UserRun.AtUser w sig d v (traceWith e sig b d))
          (keep : P (traceWith e sig b d)) : R := by
        rcases Nat.eq_or_lt_of_le hi with rfl | earlier
        · exact (ne (Option.some.inj (stop.2.symm.trans cpu.ready.slot.active))).elim
        exact ih d (by omega) (by omega) earlier cpu.ready.slot.user.cpl keep
      rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
      · exact again (Nat.lt_succ_self _) before cpu one
      · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
        exact finish ⟨ProcessBoundary.family.entry mid src log,.inr fault⟩
      · have call := src.user.issuedAt p tr issue
        have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
        exact finish ⟨ProcessBoundary.family.entry mid src log,.inl ⟨_,_,call⟩⟩
      obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
      subst z r
      have bound : j+2 ≤ l := by
        rcases Nat.eq_or_lt_of_le (show j+1 ≤ l from before) with eq | more
        · have bad := stop.2
          rw [← eq] at bad
          exact (ne (Option.some.inj (bad.symm.trans log.active))).elim
        exact more
      have leave := UserRun.UserEdge.leave (b := b) irq
      exact again (by omega) bound (irq.atUser src.user.cpu)
        (peer pending src.user (.snoc (.snoc (.zero _ _) tr.edge log) irq.trip.leave leave) ne)
    exact absurd (priv.symm.trans user) (by decide)

def FirstReturn (i : Fin 16) (ip sp : Addr) (a y : PlatformState) : Prop :=
  FreshReturn i ip sp y ∧ FreshFlags y ∧ ProcessView.Unchanged i a y ∧ FetchClear y

theorem freshVisitOfKernel
    (boot : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b l) (vis : ProcessView.FirstVisit (traceWith e sig b) i l)
    (wait : WaitingFresh i ip sp (traceWith e sig b k) (traceWith e sig b k))
    (kernel : ∀ {j v}, k ≤ j → j < l → i ≠ v → KernelVisit w e sig b j v →
      WaitingFresh i ip sp (traceWith e sig b k) (traceWith e sig b (j+1)) →
      FirstReturn i ip sp (traceWith e sig b k) (traceWith e sig b l) ∨
        ∃ d, j < d ∧ d < l ∧ (traceWith e sig b d).cpu.CPL = 3 ∧
          WaitingFresh i ip sp (traceWith e sig b k) (traceWith e sig b d)) :
    FirstReturn i ip sp (traceWith e sig b k) (traceWith e sig b l) := by
  have lt : k < l := by
    rcases Nat.lt_trichotomy k l with before | eq | before
    · exact before
    · subst l
      rcases (ProcessBoundary.family.work.physical.user boot cov first.1).hit with
        ⟨_,v,src⟩ | ⟨priv,_,_⟩
      · have same : v = i := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans vis.1.2)
        subst v
        exact absurd (src.peers.mode.symm.trans wait.context.mode) (by decide)
      exact absurd (priv.symm.trans first.1) (by decide)
    exact (first.2 l before vis.1.1).elim
  exact peerVisits (P := WaitingFresh i ip sp (traceWith e sig b k)) boot cov lt first.1
    vis.1 (fun j _ hi => vis.2 j hi) wait (fun s u path ne => s.user u path ne) kernel

end Kernel.Proofs.Direct.ProcessSwitch
