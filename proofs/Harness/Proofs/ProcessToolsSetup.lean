import Harness.Proofs.ProcessToolsFirstReturn
import Harness.Proofs.ProcessWorkspaceSpec
import Kernel.Proofs.ProcessSetupMkdir
import Kernel.Proofs.ProcessSetupInitialGoal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace (Receipt)
open ToolsShared Installer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {w t a u : CPU}

theorem FirstMkdir.setup (h : FirstMkdir r j u)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (first : FirstUser r.state k) (cov : r.Covered j) (lo : k ≤ j) :
    Kernel.Proofs.Direct.ProcessSetup.SetupReady (r.state j) := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  refine start boot first cov lo ?_ ?_
  · rw [pin_eq_pinned]
    exact h.issue.call
  · intro m _ lt
    rw [pin_eq_pinned]
    exact h.fresh m lt

theorem FirstMkdir.result (h : FirstMkdir r j u)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (first : FirstUser r.state k) (cov : r.Covered (k+n)) (lo : k ≤ j) :
    ∀ d ≤ k+n, ProcessView.Files.Applied r.state j d →
      (r.state d).cpu.GPR[0] = 0 ∨ (r.state d).cpu.GPR[0] = -17 := by
  intro d bound app
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have ready := h.setup start first (cov.mono (Nat.le_trans (Nat.le_of_lt app.order) bound)) lo
  exact handler boot first (cov.mono bound) lo (by rw [pin_eq_pinned]; exact h.issue.call)
    h.nr h.arg h.mode h.bytes ready app

theorem FirstMkdir.receipt (h : FirstMkdir r j u)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (first : FirstUser r.state k) (cov : r.Covered (k+n)) (lo : k ≤ j) (hi : j < k+n)
    (quiet : Pipes.taken r k (j-k) .command = []) :
    Receipt r k (k+n) (j,1) (.setup 0 mkdirAttempt) := by
  have pre := cov.mono (Nat.le_of_lt hi)
  have ready := h.setup start first pre lo
  have work := initial_work_root pre h.active.user ready.initial
  obtain ⟨issued,record⟩ := h.matches quiet work
  exact ⟨mkdirAttempt,rfl,issued,record,h.report (h.result start handler first cov lo)⟩

end JobChannel.HTTPS.Agent.ProcessTools
