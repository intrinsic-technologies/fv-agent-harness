import Kernel.Proofs.RunSecurity

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunSecurity
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {I : Invariant} {L : SlotFact} {prof : InterruptProfile}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
variable {i : Fin 16} {k : Nat} {t : BusCpu}

theorem ringStep (run : InductiveRun I) (live : LiveSlot I L) (rule : RingRule I L prof) :
    Kernel.Proofs.Checked.Ring3StepConfined pin prof := by
  intro w e sig b hb k i cov
  dsimp only
  intro user active
  have h := atTrace run hb (cov.mono (Nat.le_succ k))
  obtain ⟨t,ht,wr,dev⟩ := (atSlot live rule h user active).retirement run h cov
  have dma := scheduled (sig := sig) (b := b) (k := k) hb.1 ht wr.raised dev.locality dev.journal
  have state := (next_trace (b₀ := b) (sig := sig) (k := k) ht.retire).1
  have frame := h.afterService ht
  rw [← state] at frame
  refine ⟨?_,dma,?_⟩
  · rw [state]
    exact wr.system
  · rcases wr.control with ⟨user',cpu⟩ | ⟨kernel,gate,cpu⟩
    · left
      refine ⟨by rw [state]; exact user',?_⟩
      intro p slot nic
      exact (frame p nic).trans (cpu p slot)
    · right
      refine ⟨by rw [state]; exact kernel,by rw [state]; exact gate,?_⟩
      intro p slot trap nmi nic
      unfold Kernel.Proofs.Checked.NmiDeliveredAt at nmi
      rw [state] at nmi
      exact (frame p nic).trans (cpu p ⟨slot,trap,nmi⟩)

theorem ringHidden (run : InductiveRun I) (live : LiveSlot I L) (rule : RingRule I L prof) :
    Kernel.Proofs.Checked.Ring3HiddenReadConfined pin := by
  intro w e sig b hb k i m cov
  dsimp only
  intro user active backing eq
  have h := atTrace run hb cov
  have r := atRaisedSlot live rule h user active
  have test := r.hidden backing eq
  refine ⟨test.gaps (run.safe.boundary hb sig k cov),?_⟩
  intro next
  obtain ⟨t,ht,wr,dev⟩ := r.retirement run h next
  obtain ⟨same,tables⟩ := hidden_result hb.1 ht wr.raised dev.locality eq test
  obtain ⟨u,hu,bus,_⟩ := test.retire ht
  refine ⟨same,tables,t.external.ram,u.external.ram,ht.ram,hu.ram,?_⟩
  exact fun p hp => (bus.ram p (fun hs => hidden_disjoint hb.1 p hs hp)).symm

theorem ringDma (run : InductiveRun I) (live : LiveSlot I L) (rule : RingRule I L prof) :
    Kernel.Proofs.Checked.Ring3DmaReadConfined pin := by
  intro w e sig b hb k i m cov
  dsimp only
  intro user active backing owed destroy eq
  have h := atTrace run hb cov
  have r := atRaisedSlot live rule h user active
  have change : DmaChange w e sig b k (steppedWith e sig b k) m := ⟨backing,owed,destroy,eq⟩
  have test := r.dma change
  refine ⟨test.gaps (run.safe.boundary hb sig k cov),?_⟩
  intro next
  obtain ⟨t,ht,wr,dev⟩ := r.retirement run h next
  exact dma_result ht wr.raised dev.locality eq test (dev.dma change)

theorem confinement (run : InductiveRun I) (live : LiveSlot I L) (rule : RingRule I L prof) :
    Kernel.Proofs.Checked.Ring3StepConfined pin prof ∧ Kernel.Proofs.Checked.Ring3ReadConfined pin :=
  ⟨ringStep run live rule,ringHidden run live rule,ringDma run live rule⟩
end Kernel.Proofs.Direct.RunSecurity
