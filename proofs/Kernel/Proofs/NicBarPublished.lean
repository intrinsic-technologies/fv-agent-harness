import Kernel.Proofs.NicBarObservation
import Kernel.Proofs.NicBarRxCheck
import Kernel.Proofs.NicExecFlagPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat}

theorem FlagZero.pauses (h : FlagZero (traceWith e sig b) i)
    (ready : Live.Ready w e x) (path : Span e sig (Interruption w e sig) i x j y)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i) :
    FlagZero (traceWith e sig b) j := by
  have run := path.fold (fun k a => CoveredPrefix e sig b k ∧ traceWith e sig b k = a ∧
    a.nic.cfg = x.nic.cfg ∧ FlagZero (traceWith e sig b) k) ⟨cov,actual,rfl,h⟩ (by
      rintro k a c o ⟨covered,atK,cfg,zero⟩ edge irq
      obtain ⟨cov',after,_⟩ := edge.actual atK covered
      refine ⟨cov',after,edge.timing.2.2.1.trans cfg,?_⟩
      intro t hi
      rcases Nat.lt_or_eq_of_le hi with old|rfl
      · exact zero t (Nat.le_of_lt_succ old)
      have before := zero k (Nat.le_refl _)
      rw [atK] at before
      rw [after]
      have check : Checked w e sig k a c o := .inl irq
      exact (check.flagAfter ready.cpu.world (by rw [cfg]; exact ready.dma)
        (by rw [cfg]; exact ready.bar) edge).trans before)
  exact run.2.2.2

theorem publication (result : NicExec.FlagResult w e sig 0x209407 0x209411 1 i x j y)
    (ready : Live.Ready w e x) (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i)
    (zero : FlagZero (traceWith e sig b) i) :
    (∃ k, i ≤ k ∧ j = k+1 ∧ Published (traceWith e sig b) k) ∧
      Span e sig (fun _ _ _ r => r.mmioWrites = []) i x j y := by
  obtain ⟨k,a,o,rfl,path,_,_,edge,wr⟩ := result.last
  obtain ⟨covered,atK,_⟩ := path.traced actual cov
  have after := (edge.actual atK covered).2.1
  refine ⟨⟨k,path.fold (fun l _ => i ≤ l) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev),rfl,?_,?_,?_,
    zero.pauses ready path actual cov,?_⟩,?_⟩
  · rw [atK]
    exact wr.ring
  · rw [atK]
    exact wr.ip
  · rw [after]
    exact result.rip
  · rw [after]
    exact UInt32.toBitVec_inj.mp result.flag
  · exact .snoc (path.map fun _ _ _ _ _ irq => irq.tracked.quiet.2.2) edge wr.tracked.quiet.2.2

theorem publication_steps (result : NicExec.FlagResult w e sig 0x209407 0x209411 1 i x j y) :
    Span e sig (SampleStep e sig) i x j y := by
  obtain ⟨k,a,o,rfl,path,_,_,edge,wr⟩ := result.last
  refine .snoc (path.map ?_) edge ?_
  · intro l u v r _ irq
    obtain ⟨m,ret,fr⟩ := irq.quiet.retired
    refine ⟨irq.tracked.quiet.2.2,?_,m,ret,fr.mono fun _ hp => .inr (hp.bar _)⟩
    rw [irq.tracked.quiet.2.2]
    intro _ hit
    contradiction
  · refine ⟨wr.tracked.quiet.2.2,?_,_,wr.retired,(NicExec.flagKeep _ _).mono ?_⟩
    · rw [wr.tracked.quiet.2.2]
      intro _ hit
      contradiction
    · intro p hp
      unfold ConfigBytes Window at hp
      unfold Window
      omega

end Kernel.Proofs.Direct.NicBar
