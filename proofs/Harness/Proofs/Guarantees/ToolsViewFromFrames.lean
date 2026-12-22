import Harness.Proofs.Guarantees.ToolsCertifiedReturns
import Harness.Proofs.Guarantees.ProcessWorkspaceStartViewPipein

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Proofs.Direct

def ToolsFrames (r : KernelRun) (k n : Nat) : Prop :=
  ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
    ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
    (ProcessView.nr r.state j ∈ ProcessTools.nonReadCalls ∨
      (ProcessView.nr r.state j = 23 ∧ (r.state l).cpu.GPR[0] ≠ 0)) →
    ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)

theorem toolsViewOfFrames (frames : AfterStart ToolsFrames) : AfterStart ToolsView := by
  intro r ed run k n first cov
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have receipts := Harness.Proofs.Headline.bootPipeHistory.1 boot first cov
  have exits := ProcessSwitch.exit boot first cov
  rw [pin_eq_pinned] at receipts exits
  refine {
    launch := ProcessLaunch.launch Harness.Proofs.Headline.closeLaunchAtBoot.2.2.1 boot first cov
    root := ?_
    backed := ?_
    user := ?_
    resume := ?_
    pipes := receipts
    exit := exits }
  · intro i j _ le user
    exact ProcessBoundary.root boot (cov.mono le) user
  · intro i j _ le user
    exact ProcessBoundary.backed boot (cov.mono le) user
  · intro i j _ lt user
    exact Kernel.Proofs.ProcessUser.userStep Harness.Proofs.Headline.pinned.confinement
      Harness.Proofs.Headline.pinned.egress r.boot (cov.mono lt) user
  · intro i j l lo hi next
    rcases ProcessSwitch.resumeCases boot (cov.mono hi) next with done | ⟨issued,_⟩
    · rw [pin_eq_pinned] at done
      exact ProcessTools.resumeOfFull (r := r) done
    have call : ProcessView.Call large r.state i j := by
      rw [pin_eq_pinned] at issued
      exact issued
    refine .inr (.inr ⟨call,?_⟩)
    rcases ProcessSwitch.registerCases boot (cov.mono hi) next issued with
      ⟨regs,_⟩ | ⟨number,_,m,jm,ml,visit⟩
    · refine .inl ⟨regs,?_⟩
      have kept := frames r ed run k n first cov i j l lo hi next call regs
      rintro (op | failed)
      · rw [ProcessTools.ordinaryCalls,List.mem_cons] at op
        rcases op with read | rest
        · exact Pipein.readAtNext Harness.Proofs.Headline.closeLaunchAtBoot.1 boot
            (cov.mono hi) next issued read
        exact kept (.inl rest)
      exact kept (.inr failed)
    · have fresh := execReturns Harness.Proofs.Headline.closeLaunchAtBoot.1 r ed run k n first cov
        i j l m lo hi next call number jm ml visit
      exact .inr ⟨number,fresh.gpr 0 (by decide)⟩

end Harness.Proofs.ProcessWorkspace.StartView

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent Kernel.Proofs.Direct
open ProcessWorkspace

theorem toolsAtFrames (frames : AfterStart StartView.ToolsFrames) (fault : ToolsReturnStep) :
    ProcessTools.CommandCuts ∧ ProcessWorkspace.AtCuts :=
  toolsFromView (forms := ProcessSlotTransport.certifiedForm) (StartView.toolsViewOfFrames frames)
    ProcessTools.Certified.formsTransport (ProcessTools.Certified.siteFormsAtReturns fault)
    ProcessFiles.Regular.Holders.occupied

end Harness.Proofs.Headline
