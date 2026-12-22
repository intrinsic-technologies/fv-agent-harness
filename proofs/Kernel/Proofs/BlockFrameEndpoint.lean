import Kernel.Proofs.BlockFrameSelection
import Kernel.Proofs.BlockFrameRetry
import Kernel.Proofs.BlockedOriginLiveSpec
import Kernel.Proofs.ProcessPipeCallBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open SlotModel.Schedule (roundSlot)
open ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem endpointOfRetry (live : PipeRetry.BlockedLive) (retained : AtRetry) :
    PipeRetry.BlockedEndpoint := by
  intro w e sig b u ret idle first n flag d x t a j ip h
  dsimp only
  intro jd away num saved p wr
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  have jt : j ≤ t := by have := h.elapsed; omega
  have pre := cov.mono jt
  have eq := sim.state pre
  have user : User (traceWith e sig b) j (roundSlot first n) := by
    unfold User
    rw [eq]
    exact ⟨saved.issue.origin.entered.1,saved.issue.origin.entered.2.1⟩
  have frame := retained h jd ⟨user,num,away,live h jd saved⟩
  rw [← (sim.state cov).trans h.facts.actual]
  have bal : FsRun.Balanced (traceWith e sig b j).cpu.external := by
    rw [eq]
    exact (ProcessBoundary.visit h.facts.boot pre user).2.user.system.balanced
  exact frame.endpoint user jt bal p wr

end Kernel.Proofs.Direct.BlockFrame
