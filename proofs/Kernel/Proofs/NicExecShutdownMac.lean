import Kernel.Proofs.NicExecOffline
import Kernel.Proofs.NicExecFlagJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i k j : Nat} {o : StepObs}

theorem ZeroStore.cursor (zero : ZeroStore e sig k a c)
    (cur : RunMac.Cursor w e sig b k a) (hw : valid w)
    (edge : Edge e sig k a c o) (silent : NicAdmin.Silent k a c o) :
    RunMac.Cursor w e sig b (k+1) c := by
  obtain ⟨cov,post,obs⟩ := edge.actual cur.state cur.covers
  refine ⟨?_,cov,post⟩
  have pre := cur.state
  have f := cur.fresh
  subst a
  subst c
  subst o
  have off := zero.flag
  have check : MacLog.Checks w e sig b k :=
    .empty zero.replay zero.protect zero.mac
      (.inactive (RunMac.silentAt silent silent.before f.off)
        (RunMac.silentAt silent silent.after off))
  have now := check.advance hw f.hist
  refine ⟨now,?_,off,f.pre.succ (by rw [zero.next]; decide),?_⟩
  · intro n seen
    obtain ⟨v,mem⟩ := ((f.hist.update now).mp seen).resolve_left (f.unused n)
    exact zero.mac n v mem
  · intro l lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | rfl
    · exact f.checked l prev
    · exact check

theorem ClearStep.cursor (step : ClearStep w e sig k a c o)
    (cur : RunMac.Cursor w e sig b k a) (hw : valid w)
    (edge : Edge e sig k a c o) (silent : NicAdmin.Silent k a c o) :
    RunMac.Cursor w e sig b (k+1) c := by
  have dma := cur.fresh.hist.dma
  have bar := cur.fresh.hist.bar
  rw [cur.state] at dma bar
  rcases step.effect hw edge dma bar with safe | zero
  · exact cur.step hw edge (.ordinary safe) silent safe.1.nextRing
  · exact zero.cursor cur hw edge silent

def ShutdownIssued (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i x y obs => ClearStep w e sig i x y obs ∨ RunMac.Issued e sig i x y obs

theorem shutdownIssued (path : Span e sig (ShutdownStep w e sig) i a j c)
    (ring : c.cpu.CPL = 0) : Span e sig (ShutdownIssued w e sig) i a j c := by
  induction path with
  | zero => exact .zero _ _
  | snoc _ edge q ih =>
    rcases q with (clear|bar) | (guard|flow|load|bar)
    · exact (ih clear.1.ring).snoc edge (.inl clear)
    · exact (ih bar.ring).snoc edge (.inr (.bar bar))
    · exact (ih guard.1.ring).snoc edge (.inr (.quiet guard))
    · exact (ih flow.1.ring).snoc edge (.inr ⟨.flow flow,ring⟩)
    · have prev := RunMac.Issued.poll load
      rcases load with irq | ⟨_,_,issued⟩
      · exact (ih irq.quiet.ring).snoc edge (.inr prev)
      · exact (ih issued.before.cpu.core.priv).snoc edge (.inr prev)
    · exact (ih bar.ring).snoc edge (.inr (.bar bar))

theorem shutdownCursor (cur : RunMac.Cursor w e sig b i a) (live : Live.Ready w e c)
    (path : Span e sig (ShutdownStep w e sig) i a j c)
    (silence : Span e sig NicAdmin.Silent i a j c) :
    RunMac.Cursor w e sig b j c := by
  have actual := (silence.traced cur.state cur.covers).2.2
  have issued := shutdownIssued path live.cpu.core.priv
  refine (issued.fold (fun k x => i ≤ k ∧ (k ≤ j → RunMac.Cursor w e sig b k x))
    ⟨Nat.le_refl _,fun _ => cur⟩ ?_).2 (Nat.le_refl _)
  rintro k x y obs ⟨lo,prev⟩ edge q
  refine ⟨Nat.le.step lo,?_⟩
  intro hi
  have h := prev (Nat.le_of_succ_le hi)
  obtain ⟨_,post,out⟩ := edge.actual h.state h.covers
  have step := actual k lo hi
  rw [h.state,post,out] at step
  rcases q with clear | ⟨cpu,ring⟩
  · exact clear.cursor h live.cpu.world edge step
  · exact h.step live.cpu.world edge cpu step ring

end Kernel.Proofs.Direct.NicExec
