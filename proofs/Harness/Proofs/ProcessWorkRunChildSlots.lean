import Harness.Proofs.ProcessWorkRunChildWire
import Kernel.Proofs.ChildBirthPeer
import Kernel.Proofs.ChildBirthDup
import Kernel.Proofs.ChildCreateApproach
import Kernel.Proofs.ProcessFilesPhysical

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next User link nr)
open Kernel.Proofs.Direct
open ChildCreate (SlotFrame ApproachFrame Binding)
open JobChannel.HTTPS.Agent Harness.Spec.Runtime

variable {r : KernelRun} {q : Fin 16} {j l m h k i b : Nat}

theorem stableSlots (stable : BlockFrame.AtUser) (cov : r.Covered l)
    (le : j ≤ l) (start : (r.state j).cpu.CPL = 3) (stop : User r.state l q)
    (live : ∀ u, j ≤ u → u ≤ l → Transport.live link (r.state u) q)
    (allowed : ∀ u, j ≤ u → u < l → Call large r.state q u →
      nr r.state u ∉ [4,5,23,27,28,29]) :
    SlotFrame (r.state j) (r.state l) q := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  suffices all : ∀ d a z, z-a = d → j ≤ a → a ≤ z → z ≤ l →
      (r.state a).cpu.CPL = 3 → User r.state z q →
      SlotFrame (r.state a) (r.state z) q from
    all _ j l rfl (Nat.le_refl _) le (Nat.le_refl _) start stop
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a z len low ord hi atA atZ
    rcases Nat.eq_or_lt_of_le ord with eq | lt
    · subst z
      exact .refl _ _
    by_cases middle : ∃ u, a < u ∧ u < z ∧ User r.state u q
    · obtain ⟨u,au,uz,visit⟩ := middle
      exact (ih (u-a) (by omega) a u rfl low (by omega) (by omega) atA visit).trans
        (ih (z-u) (by omega) u z rfl (by omega) (by omega) hi visit.1 atZ)
    have guard : BlockFrame.Guard r.state q a z := by
      refine ⟨atA,?_,fun u au uz user => middle ⟨u,au,uz,user⟩,
        fun u au uz => live u (Nat.le_trans low au) (Nat.le_trans uz hi)⟩
      intro call
      rw [pin_eq_pinned] at call
      exact allowed a low (Nat.lt_of_lt_of_le lt hi) call
    exact ChildBirth.sameSlots (stable boot (cov.mono hi) atZ q a lt guard)
      (ChildBirth.atUser boot (cov.mono (Nat.le_trans ord hi)) atA).2
      (ChildBirth.atUser boot (cov.mono hi) atZ.1).2

theorem Quiet.slots (gap : Quiet r q j l) (stable : BlockFrame.AtUser)
    (cov : r.Covered l) (start : User r.state j q) (stop : User r.state l q)
    (live : ∀ u, j ≤ u → u ≤ l → Transport.live link (r.state u) q) :
    SlotFrame (r.state j) (r.state l) q :=
  stableSlots stable cov gap.le start.1 stop live
    fun u lo hi call => (gap.silent u lo hi call).elim

theorem answerSlots {x : PlatformState} {res : BitVec 64}
    (frame : ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (stop : User r.state h q)
    (live : ∀ u, j ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (next : Next r.state q j l) (gap : Quiet r q l h)
    (lo : j < m) (hi : m ≤ l)
    (answer : RunGuardCold.AnswerReady r.world r.env r.signals r.initial
      (Assembly.Slice.UserResources r.world) q res m x) :
    SlotFrame x (r.state h) q := by
  obtain ⟨u,mu,ul,user,first⟩ :=
    ChildCreate.firstAfter (s := r.state) hi next.stop.1
  have uh := Nat.le_trans ul gap.le
  have ju := Nat.lt_of_lt_of_le lo mu
  have early := frame (ProcessSwitch.approachAnswer answer) q answer.runnable mu
    (cov.mono uh) user first
    (fun t mt tu => live t (Nat.le_trans (Nat.le_of_lt lo) mt) (Nat.le_trans tu uh))
  refine early.trans (stableSlots stable cov uh user stop
    (fun t ut th => live t (Nat.le_trans (Nat.le_of_lt ju) ut) th) ?_)
  intro t ut th call
  rcases Nat.lt_or_ge t l with lt | ge
  · exact (next.away t (Nat.lt_of_lt_of_le ju ut) lt ⟨call.1,call.2.1⟩).elim
  exact (gap.silent t ge th call).elim

theorem Dup.after {d : BitVec 64} (dup : Dup r q j d)
    (frame : ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (stop : User r.state h q)
    (live : ∀ u, j ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (next : Next r.state q j l) (gap : Quiet r q l h) :
    ∃ t, t < l ∧ ProcessView.Files.Applied r.state j t ∧ SlotFrame (r.state t) (r.state h) q := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : Call pin r.state q j := by rw [pin_eq_pinned]; exact dup.call
  have cut := cov.mono gap.le
  have sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cut.mono next.order) call
  have pre := sim.state (cut.mono (Nat.le_of_lt next.order))
  have user := next.stop.1
  change (Kernel.Spec.Execution.traceWith r.env r.signals r.initial l).cpu.CPL = 3 at user
  rw [sim.state cut] at user
  obtain ⟨t,m,x,res,tm,ml,app,tables,answer⟩ :=
    ChildBirth.dupCells ent issued
      (by rw [← pre]; exact congrArg BitVec.toNat dup.number) next.order user
  have lt := Nat.lt_of_lt_of_le tm ml
  have before := cut.mono (Nat.le_of_lt lt)
  have actual := ProcessFiles.physicalApplied sim before app
  have rest := answerSlots frame stable cov stop live next gap
    (Nat.lt_trans app.order tm) ml answer
  refine ⟨t,lt,actual,?_⟩
  change SlotFrame (Kernel.Spec.Execution.traceWith r.env r.signals r.initial t) _ _
  rw [sim.state before]
  exact (SlotFrame.same (x := Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial t) (y := x) (FsRun.TableBytes.channels tables) q).trans rest

end Harness.Proofs.ProcessWorkRun.Child
