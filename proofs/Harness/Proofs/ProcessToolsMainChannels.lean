import Harness.Proofs.ProcessToolsParent
import Harness.Proofs.ProcessToolsVisits
import Kernel.Proofs.ProcessDescriptorsPhysical

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next FirstVisit)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessDescriptors (Rebinds bootIndex)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness (Pipe)

variable {r : KernelRun} {k n j l : Nat}

def Channels (r : KernelRun) (k j : Nat) : Prop :=
  ∀ h, k ≤ h → h < j → Call large r.state 1 h → ParentCall r k h ∧
    (ProcessView.nr r.state h = 5 → 2 ≤ (r.state h).cpu.GPR[7].toNat)

theorem Channels.next (prior : Channels r k j) (edge : Next r.state 1 j l)
    (step : Call large r.state 1 j → ParentCall r k j ∧
      (ProcessView.nr r.state j = 5 → 2 ≤ (r.state j).cpu.GPR[7].toNat)) : Channels r k l := by
  intro h lo hi call
  rcases Nat.lt_trichotomy h j with lt | eq | gt
  · exact prior h lo lt call
  · subst h
    exact step call
  · exact (edge.away h gt hi ⟨call.1,call.2.1⟩).elim

theorem Channels.quiet (prior : Channels r k j) (edge : Next r.state 1 j l)
    (miss : ¬ Call large r.state 1 j) : Channels r k l :=
  prior.next edge (fun call => (miss call).elim)

private theorem Channels.retained (prior : Channels r k j) (kernel : Kernel)
    (cov : r.Covered (k+n)) (pv : ToolsView r k n)
    (hi : j ≤ k+n) (call : Call large r.state 1 j) {d : Nat} (small : d < 2)
    (h : Nat) (lo : k ≤ h) (lt : h < j) (prev : Call pin r.state 1 h) :
    ¬ Rebinds (r.state h) d := by
  rw [pin_eq_pinned] at prev
  obtain ⟨parent,close⟩ := prior h lo lt prev
  have excluded := parent.noRebinding
  have exit : ProcessView.nr r.state h ≠ 25 := by
    intro eq
    have user : ProcessView.User r.state j 1 := ⟨call.1,call.2.1⟩
    exact pv.exit 1 h lo (Nat.lt_of_lt_of_le lt hi) prev eq j lt hi user
      ((tools_pid kernel (cov.mono hi) user).trans
        (tools_pid kernel (cov.mono (Nat.le_trans (Nat.le_of_lt lt) hi)) ⟨prev.1,prev.2.1⟩).symm)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at excluded
  unfold ProcessView.nr at close excluded exit
  intro rebind
  unfold Rebinds at rebind
  split at rebind <;> first | exact rebind | omega

theorem Channels.endpoint (prior : Channels r k j) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (hi : j ≤ k+n) (call : Call large r.state 1 j) {d : Fin 32} {p : Pipe} {wr : Bool}
    (small : d.val < 2) (sel : d.val = (r.state j).cpu.GPR[7].toNat)
    (idx : Transport.endpoint 1 d.val = bootIndex (Pipes.index p) wr + 1) :
    ProcessView.Endpoint r.state 1 j (Pipes.index p) wr := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have hit : Call pin r.state 1 j := by rw [pin_eq_pinned]; exact call
  exact Kernel.Proofs.Direct.ProcessDescriptors.endpoint
    (fd := d) (i := 1) (p := Pipes.index p) (write := wr)
    boot first (cov.mono hi) hit sel idx (prior.retained kernel cov pv hi call small)

theorem Channels.command (prior : Channels r k j) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (hi : j ≤ k+n) (call : Call large r.state 1 j) (sel : (r.state j).cpu.GPR[7] = 0) :
    ProcessView.Endpoint r.state 1 j (Pipes.index .command) false :=
  prior.endpoint kernel first cov pv hi call (d := 0) (p := .command) (wr := false)
    (by decide) (by rw [sel]; rfl) (by decide)

theorem Channels.result (prior : Channels r k j) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (hi : j ≤ k+n) (call : Call large r.state 1 j) (sel : (r.state j).cpu.GPR[7] = 1) :
    ProcessView.Endpoint r.state 1 j (Pipes.index .result) true :=
  prior.endpoint kernel first cov pv hi call (d := 1) (p := .result) (wr := true)
    (by decide) (by rw [sel]; rfl) (by decide)

end JobChannel.HTTPS.Agent.ProcessTools.Main
