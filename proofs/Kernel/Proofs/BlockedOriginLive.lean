import Kernel.Proofs.BlockedOriginLiveSpec
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem blockedLive : BlockedLive := by
  intro w e sig b u ret idle first n flag d x t a j ip h
  dsimp only
  intro jd saved r jr rt
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  have jt : j ≤ t := by have := h.elapsed; omega
  have atJ := sim.state (cov.mono jt)
  rw [atJ] at saved
  have call := saved.issue.origin.entered
  have user : User (traceWith e sig b) j (roundSlot first n) := by
    unfold User
    rw [atJ]
    exact ⟨call.1,call.2.1⟩
  have src := (ProcessBoundary.visit h.facts.boot (cov.mono jt) user).2
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have landed := saved.held (y := a) (ParkOutside.peer fr _).held
  rw [← h.facts.actual] at landed
  have live := (SlotModel.ProcessRun.Orphan.frame_live
    (c := Checked.Execution.traceWith e sig b t)
    (.refl _) (roundSlot first n)).mpr (.inr landed.state)
  obtain ⟨_,lo,start⟩ := RunIngress.firstUserUpTo _ t h.facts.seen
  have hist := ((ProcessBoundary.family.work.physical.controls h.facts.boot start lo
    h.facts.covered).2 h.facts.seen).history
  rw [sim.state (cov.mono rt)]
  exact hist.same j jt call.1 _ (.inl src.user.runnable) live
    (congrArg UInt32.toNat landed.pid) r jr rt

end Kernel.Proofs.Direct.PipeRetry
