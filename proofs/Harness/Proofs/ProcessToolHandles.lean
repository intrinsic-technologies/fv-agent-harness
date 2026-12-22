import Harness.Proofs.ProcessToolOpen

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n h j fd : Nat} {path : Workspace.Name}

def NoRebind (r : KernelRun) (l j : Nat) : Prop :=
  ∀ m, l ≤ m → m < j → Call Spec.Runtime.large r.state 1 m →
    nr r.state m ∉ [5,23,25,28,29]

def OpenUse (r : KernelRun) (k j fd : Nat) (path : Workspace.Name) (h : Nat) : Prop :=
  k ≤ h ∧ Call Spec.Runtime.large r.state 1 h ∧ (r.state h).cpu.GPR[0] = 4 ∧
  WorkPath (r.state h) 1 (r.state h).cpu.GPR[7].toNat path ∧
  pid r.state h 1 = pid r.state j 1 ∧
  ∃ l ≤ j, Next r.state 1 h l ∧ (r.state l).cpu.GPR[0].toInt ≥ 0 ∧
    (r.state l).cpu.GPR[0].toNat = fd ∧ NoRebind r l j

def OpenHistory (r : KernelRun) (k stop : Nat) : Prop :=
  ∀ h t j, k ≤ h → t < j → j ≤ stop →
    Call Spec.Runtime.large r.state 1 h → (r.state h).cpu.GPR[0] = 4 →
    Files.Applied r.state h t → (r.state t).cpu.GPR[0].toInt ≥ 0 →
    User r.state j 1 → pid r.state h 1 = pid r.state j 1 → NoRebind r t j →
    ∀ o u, Files.File (r.state t) 1 (r.state t).cpu.GPR[0].toNat o u →
      ∀ l, t ≤ l → l ≤ j →
        Files.File (r.state l) 1 (r.state t).cpu.GPR[0].toNat o u ∧
        Files.generation (fsRam r l) u = Files.generation (fsRam r t) u

theorem recover_open
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (bound : j ≤ k+n) (user : User r.state j 1)
    (used : OpenUse r k j fd path h) :
    WorkFd (r.state j) 1 fd ∧ ∃ u, OpenedAt r k j 1 fd u path h := by
  obtain ⟨lo,entry,call,location,same,l,le,next,ok,result,away⟩ := used
  have number : Files.Number (r.state h) 1 := by
    unfold Files.Number
    rw [call]
    exact .inl (by decide)
  obtain ⟨t,before,applied,returned,_⟩ :=
    files.returned 1 h l lo (Nat.le_trans le bound) entry number next
  rw [returned] at ok result
  have noRebind : NoRebind r t j := by
    intro m low high issued
    rcases Nat.lt_or_ge m l with early | late
    · have order := applied.order
      exact False.elim (next.away m (by omega) early ⟨issued.1,issued.2.1⟩)
    · exact away m late high issued
  have stable := kept h t j lo (by omega) bound entry call applied ok user same noRebind
  rw [result] at stable
  exact opened_file files outside lo (by omega) bound entry call location applied ok result stable

end Harness.Proofs.ProcessToolFiles
