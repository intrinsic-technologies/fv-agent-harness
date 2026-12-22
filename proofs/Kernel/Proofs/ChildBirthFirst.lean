import Kernel.Proofs.ChildBirthPeer
import Kernel.Proofs.ProcessForkChildReady

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true
namespace Kernel.Proofs.Direct.ChildBirth
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView (link)
open ChildCreate (SlotFrame)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {d j i : Nat} {p parent : Fin 16}

theorem firstSlots (frame : ChildCreate.ApproachFrame) (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) parent i)
    (nr : ProcessView.nr (traceWith e sig b) i = 22)
    (app : ProcessView.Files.Applied (traceWith e sig b) i d)
    (pos : 0 < (traceWith e sig b d).cpu.GPR[0].toInt)
    (run : Transport.procField link (traceWith e sig b d) p link.procStateOff = 1)
    (result : (ProcessView.pid (traceWith e sig b) d p).toNat =
      (traceWith e sig b d).cpu.GPR[0].toNat)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) p) :
    SlotFrame (traceWith e sig b d) (traceWith e sig b j) p := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have cut := cov.mono (Nat.le_of_lt lt)
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cut.mono app.order) call
  have checked : ProcessView.Files.Applied (Checked.Execution.traceWith e sig b) i d := by
    refine ⟨app.order,?_,?_,?_⟩
    · intro u lo hi
      rw [← sim.state (cut.mono hi)]
      exact app.kernel u lo hi
    · rw [← sim.state cut]
      exact app.pc
    · intro u lo hi
      rw [← sim.state (cut.mono (Nat.le_of_lt hi))]
      exact app.first u lo hi
  have pre := sim.state (cut.mono (Nat.le_of_lt app.order))
  unfold ProcessView.pid at result
  rw [sim.state cut] at pos run result
  obtain ⟨m,y,lo,hi,ready,_,_,_,runnable,files⟩ :=
    ProcessFiles.forkChildReady (q := p) ent issued (by rw [← pre]; exact nr)
      checked pos run result lt (by rw [← sim.state cov]; exact user)
  have held := frame (ProcessSwitch.approachAnswer ready) p runnable hi cov user
    (fun u a b => gap u (Nat.lt_of_lt_of_le lo a) b)
    (fun u a b => live u (Nat.le_trans (Nat.le_of_lt lo) a) b)
  rw [sim.state cut]
  exact SlotFrame.trans (SlotFrame.files (x := Checked.Execution.traceWith e sig b d)
    (y := y) files p) held

omit [Kernel.Proofs.NetworkConfig] in
private theorem previous (s : TraceStates) {d n : Nat} (le : d ≤ n) :
    ∃ u, d ≤ u ∧ u ≤ n ∧ (u = d ∨ (s u).cpu.CPL = 3) ∧
      ∀ t, u < t → t ≤ n → (s t).cpu.CPL ≠ 3 := by
  induction le with
  | refl => exact ⟨d,Nat.le_refl _,Nat.le_refl _,.inl rfl,fun t lo hi => by omega⟩
  | @step n le ih =>
    by_cases visit : (s (n+1)).cpu.CPL = 3
    · exact ⟨n+1,by omega,Nat.le_refl _,.inr visit,fun t lo hi => by omega⟩
    obtain ⟨u,lo,hi,atU,gap⟩ := ih
    refine ⟨u,lo,by omega,atU,?_⟩
    intro t a b
    rcases Nat.eq_or_lt_of_le b with rfl | lt
    · exact visit
    exact gap t a (Nat.le_of_lt_succ lt)

theorem beforeFirstCall (stable : BlockFrame.AtUser) (frame : ChildCreate.ApproachFrame) (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) parent i)
    (nr : ProcessView.nr (traceWith e sig b) i = 22)
    (app : ProcessView.Files.Applied (traceWith e sig b) i d)
    (pos : 0 < (traceWith e sig b d).cpu.GPR[0].toInt)
    (run : Transport.procField link (traceWith e sig b d) p link.procStateOff = 1)
    (result : (ProcessView.pid (traceWith e sig b) d p).toNat =
      (traceWith e sig b d).cpu.GPR[0].toNat)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (silent : ∀ u, d < u → u < j → ¬ ProcessView.Call pin (traceWith e sig b) p u)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) p) :
    SlotFrame (traceWith e sig b d) (traceWith e sig b j) p := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨u,lo,hi,caseU,gap⟩ := previous (traceWith e sig b) (d := d) (n := j-1) (by omega)
    have uj : u < j := by omega
    by_cases start : u = d
    · subst u
      exact firstSlots frame boot cov lt call nr app pos run result user
        (fun t a b => gap t a (by omega)) live
    have du := Nat.lt_of_le_of_ne lo (Ne.symm start)
    have earlier := caseU.resolve_left start
    have cut := cov.mono (Nat.le_of_lt uj)
    have quietU : ∀ t, d < t → t < u → ¬ ProcessView.Call pin (traceWith e sig b) p t :=
      fun t a b => silent t a (Nat.lt_trans b uj)
    have liveU : ∀ t, d ≤ t → t ≤ u → Transport.live link (traceWith e sig b t) p :=
      fun t a b => live t a (Nat.le_trans b (Nat.le_of_lt uj))
    have prior : SlotFrame (traceWith e sig b d) (traceWith e sig b u) p := by
      apply ih u uj cut du <;> assumption
    obtain ⟨⟨v,visit⟩,after⟩ := atUser boot cov user
    have guard : BlockFrame.Guard (traceWith e sig b) p u j :=
      ⟨earlier,fun next => (silent u du uj next).elim,
        fun t a b active => gap t a (by omega) active.1,
        fun t a b => live t (Nat.le_trans lo a) b⟩
    exact prior.trans (sameSlots (stable boot cov visit p u uj guard)
      (atUser boot cut earlier).2 after)

end Kernel.Proofs.Direct.ChildBirth
