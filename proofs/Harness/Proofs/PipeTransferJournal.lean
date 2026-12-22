import Harness.Proofs.PipePublicationSteps
import Harness.Spec.Platform.Route
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open _root_.JobChannel.Harness Harness.Spec.Runtime
variable {j : Journal} {m : Ram} {a b : Slot} {d : Pipe}

theorem update_sent (j : Journal) (a b : Slot) :
    (update j a b).sent = j.sent ++ increase j a b := by
  simp only [update,increase]
  cases j.lost <;> cases b.allocated <;> simp [commit,retire]

theorem update_taken (j : Journal) (a b : Slot) :
    (update j a b).taken = j.taken ++ decrease j a b := by
  simp only [update,decrease]
  cases j.lost <;> cases b.allocated <;> simp [commit,retire]

theorem published (h : increase j a b ≠ []) :
    j.lost = none ∧ b.allocated = true ∧ a.buffer.used < b.buffer.used ∧
    increase j a b = pushed j a b ∧ decrease j a b = [] := by
  unfold increase at h ⊢
  unfold decrease
  split at h <;> try contradiction
  rename_i live
  rw [ite_eq_left live,ite_eq_left live]
  have lt : a.buffer.used < b.buffer.used := Nat.lt_of_not_ge fun le => h (pushed_nil j le)
  exact ⟨live.1,live.2,lt,rfl,popped_nil j (Nat.le_of_lt lt)⟩

theorem delivered (h : decrease j a b ≠ []) :
    j.lost = none ∧ b.allocated = true ∧ b.buffer.used < a.buffer.used ∧
    decrease j a b = popped j a b ∧ increase j a b = [] := by
  unfold decrease at h ⊢
  unfold increase
  split at h <;> try contradiction
  rename_i live
  rw [ite_eq_left live,ite_eq_left live]
  have lt : b.buffer.used < a.buffer.used := Nat.lt_of_not_ge fun le => h (popped_nil j le)
  exact ⟨live.1,live.2,lt,rfl,pushed_nil j (Nat.le_of_lt lt)⟩

variable {r : KernelRun} {k n i t : Nat} {d : Pipe}

theorem sent_next (r : KernelRun) (k n : Nat) (d : Pipe) :
    sent r k (n+1) d = sent r k n d ++ written r k n d := update_sent ..

theorem taken_next (r : KernelRun) (k n : Nat) (d : Pipe) :
    taken r k (n+1) d = taken r k n d ++ read r k n d := update_taken ..

theorem Frames.cut (h : Frames r k n) (le : t ≤ n) : Frames r k t :=
  ⟨h.start,fun _ lt => h.keep _ (Nat.lt_of_lt_of_le lt le)⟩

theorem Frames.valid (h : Frames r k n) (d : Pipe) :
    (record r k n d).Valid (slot r k n d) := by
  induction n with
  | zero => exact (initial h.start d).1
  | succ n ih =>
    exact (ih (h.cut (Nat.le_succ n))).update (h.keep n (Nat.lt_succ_self n) d)

theorem Frames.account (h : Frames r k n) (d : Pipe) :
    taken r k n d ++ (record r k n d).rest (slot r k n d) = sent r k n d ∧
      taken r k n d <+: sent r k n d ∧ (sent r k n d).drop (taken r k n d).length =
        (record r k n d).rest (slot r k n d) :=
  ⟨(h.valid d).2,(h.valid d).prefixOf,(h.valid d).remaining⟩

theorem longer (le : t ≤ n) (r : KernelRun) (k : Nat) (d : Pipe) :
    sent r k t d <+: sent r k n d ∧ taken r k t d <+: taken r k n d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction i with
  | zero => exact ⟨List.prefix_rfl,List.prefix_rfl⟩
  | succ i ih =>
    rw [Nat.add_succ,sent_next,taken_next]
    exact ⟨ih.1.trans (List.prefix_append _ _),ih.2.trans (List.prefix_append _ _)⟩

end JobChannel.HTTPS.Agent.Pipes
