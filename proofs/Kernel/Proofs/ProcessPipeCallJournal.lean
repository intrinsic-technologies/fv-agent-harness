import Kernel.Proofs.ProcessPipeCallEffect
import Kernel.Proofs.ProcessRingsEdge

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessRings
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s r : TraceStates} {p : Rings.Pipe} {k n : Nat}

theorem replayAllocation (eq : ∀ i ≤ k+n, s i = r i) (live : Rings.live s k p n) :
    Rings.live r k p n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Rings.live] at live ⊢
    refine ⟨ih (fun i le => eq i (by omega)) live.1,?_⟩
    unfold Rings.allocated
    rw [← eq _ (Nat.le_refl _)]
    exact live.2

theorem replayEdge {read : Nat → Rings.Pipe → Prop} (eq : ∀ i ≤ k+n+1, s i = r i)
    (edge : RowEdge read r k n) : RowEdge read s k n := by
  have h := eq (k+n) (by omega)
  have h' := eq (k+n+1) (by omega)
  intro q live
  rcases edge q (replayAllocation (fun i le => eq i (by omega)) live) with
    ⟨⟨cnt,hd,cells⟩,no⟩ | ⟨cpl,rip,⟨cnt,hd,cells⟩⟩ | ⟨cpl,rip,reg,⟨hd,cells,grow,bound⟩⟩ |
    ⟨site,ctx⟩
  · refine .inl ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa only [Rings.count,h,h'] using cnt
    · simpa only [head,h,h'] using hd
    · simpa only [Cells,Rings.cell,h,h'] using cells
    · simpa only [HeadSite,h,h'] using no
  · refine .inr (.inl ⟨by rw [h]; exact cpl,by rw [h]; exact rip,⟨?_,?_,?_⟩⟩)
    · simpa only [Rings.count,h,h'] using cnt
    · simpa only [head,h,h'] using hd
    · simpa only [Rings.count,head,Rings.cell,h,h'] using cells
  · refine .inr (.inr (.inl ⟨by rw [h]; exact cpl,by rw [h]; exact rip,
      by rw [h]; exact reg,⟨?_,?_,?_,?_⟩⟩))
    · simpa only [head,h,h'] using hd
    · simpa only [Cells,Rings.cell,h,h'] using cells
    · simpa only [Rings.count,h,h'] using grow
    · simpa only [Rings.count,h,h'] using bound
  · exact .inr (.inr (.inr ⟨by simpa only [ConsumeSite,h] using site,ctx⟩))

variable [Kernel.Proofs.NetworkConfig]

theorem replayConsume {m : Nat} (sim : Refinement.Match e sig b)
    (first : FirstUser (Kernel.Spec.Execution.traceWith e sig b) k)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b (k+n)) (lt : m < n)
    (ctx : ∃ v, Consume v e sig b (k+m) p) :
    ConsumeTick (Kernel.Spec.Execution.traceWith e sig b) k m p ∧
    (HeadSite (Kernel.Spec.Execution.traceWith e sig b) (k+m) p →
      Completed (Kernel.Spec.Execution.traceWith e sig b) k p m (n-1)) := by
  obtain ⟨_,h⟩ := ctx
  rcases h.effectOfMatch (N := n-1) sim first (cov.mono (by omega)) (by omega) with
    ⟨site,done,adv⟩ | ⟨no,reg,opened⟩
  · exact ⟨.inr (.inl ⟨site,adv⟩),fun _ => done⟩
  · exact ⟨.inr (.inr ⟨no,reg,opened⟩),fun site => (no site).elim⟩

end Kernel.Proofs.Direct.ProcessPipeCall
