import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.KernelRamfs (inoId byte size)

variable {r : KernelRun} {k i j t h l pos : Nat} {u : Files.Inode} {b : UInt8} {p : Fin 16}

theorem written_order (issue : Written r h l p u pos b) : h < l :=
  issue.2.2.1.order

private theorem cannot_cross (issue : Written r h l p u pos b)
    (user : (r.state i).cpu.CPL = 3) (prior : h < i) : l < i := by
  apply Nat.lt_of_not_ge
  intro latter
  have zero := issue.2.2.1.kernel i prior latter
  rw [user] at zero
  contradiction

theorem source_initial (present : pos < size (fsRam r k) u) :
    ByteSource r k k u pos (byte (fsRam r k) u pos) := by
  refine ⟨k, Nat.le_refl _, Nat.le_refl _, .inl rfl, ?_, ?_⟩
  · intro l lower upper
    obtain rfl := Nat.le_antisymm lower upper
    exact ⟨rfl, present, rfl⟩
  · intro h l p c lo hi issue
    have order := written_order issue
    omega

theorem source_written (lower : k ≤ i) (upper : t ≤ j)
    (kernel : ∀ l, i < l → l < j → (r.state l).cpu.CPL ≠ 3)
    (wrote : Written r i t p u pos b)
    (survives : ∀ l, t ≤ l → l ≤ j →
      inoId (fsRam r l) u = inoId (fsRam r j) u ∧ pos < size (fsRam r l) u ∧
        byte (fsRam r l) u pos = b) :
    ByteSource r k j u pos b := by
  have order := written_order wrote
  refine ⟨t, by omega, upper, .inr ⟨i,p,lower,wrote⟩, survives, ?_⟩
  intro h l q c lo hi issue
  have order' := written_order issue
  exact kernel h (by omega) (by omega) issue.1.1

theorem source_preserved (lower : i ≤ j) (user : (r.state i).cpu.CPL = 3)
    (kernel : ∀ l, i < l → l < j → (r.state l).cpu.CPL ≠ 3)
    (old : ByteSource r k i u pos b)
    (survives : ∀ l, i ≤ l → l ≤ j →
      inoId (fsRam r l) u = inoId (fsRam r j) u ∧ pos < size (fsRam r l) u ∧
        byte (fsRam r l) u pos = b)
    (away : ∀ l p c, l ≤ j → ¬ Written r i l p u pos c) :
    ByteSource r k j u pos b := by
  obtain ⟨t, lo, hi, src, past, latest⟩ := old
  refine ⟨t, lo, by omega, src, ?_, ?_⟩
  · intro l left right
    rcases Nat.le_total i l with later | earlier
    · exact survives l later right
    · have before := past l left earlier
      exact ⟨before.1.trans (survives i (Nat.le_refl _) lower).1, before.2⟩
  · intro h l q c left right issue
    have order := written_order issue
    rcases Nat.lt_trichotomy h i with earlier | eq | later
    · exact latest h l q c left (Nat.le_of_lt (cannot_cross issue user earlier)) issue
    · subst h
      exact away l q c right issue
    · exact kernel h later (by omega) issue.1.1

def Survives (r : KernelRun) (i j : Nat) (u : Files.Inode) (pos : Nat) : Prop :=
  ∀ l, i ≤ l → l ≤ j →
    inoId (fsRam r l) u = inoId (fsRam r j) u ∧ pos < size (fsRam r l) u ∧
      byte (fsRam r l) u pos = byte (fsRam r j) u pos

def ByteVisit (r : KernelRun) (i j : Nat) : Prop :=
  ∀ u, ∀ pos < size (fsRam r j) u,
    (Survives r i j u pos ∧ ∀ l p c, l ≤ j → ¬ Written r i l p u pos c) ∨
    ∃ t p, t < j ∧ Written r i t p u pos (byte (fsRam r j) u pos) ∧
      inoId (fsRam r i) u = inoId (fsRam r j) u ∧ Survives r t j u pos

def ByteHistory (r : KernelRun) (k stop : Nat) : Prop :=
  ∀ i j, k ≤ i → i < j → j ≤ stop → (r.state i).cpu.CPL = 3 → (r.state j).cpu.CPL = 3 →
    (∀ l, i < l → l < j → (r.state l).cpu.CPL ≠ 3) → ByteVisit r i j

private theorem previous_user (first : (r.state k).cpu.CPL = 3) (prior : k < j) :
    ∃ i, k ≤ i ∧ i < j ∧ (r.state i).cpu.CPL = 3 ∧
      ∀ l, i < l → l < j → (r.state l).cpu.CPL ≠ 3 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases now : (r.state j).cpu.CPL = 3
    · exact ⟨j, by omega, by omega, now, fun l lo hi => False.elim (by omega)⟩
    · have lt : k < j := by
        have ne : k ≠ j := by rintro rfl; contradiction
        omega
      obtain ⟨i, low, up, user, none⟩ := ih lt
      refine ⟨i, low, by omega, user, ?_⟩
      intro l lo hi
      by_cases eq : l = j
      · exact eq.symm ▸ now
      · exact none l lo (by omega)

theorem byte_source {stop : Nat}
    (history : ByteHistory r k stop) (first : (r.state k).cpu.CPL = 3)
    (lo : k ≤ j) (hi : j ≤ stop) (user : (r.state j).cpu.CPL = 3)
    (present : pos < size (fsRam r j) u) :
    ByteSource r k j u pos (byte (fsRam r j) u pos) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases eq : k = j
    · subst j
      exact source_initial present
    obtain ⟨i, low, up, start, kernel⟩ := previous_user first (show k < j by omega)
    rcases history i j low up hi start user kernel u pos present with
      ⟨kept, untouched⟩ | ⟨t, p, before, written, _, kept⟩
    · obtain ⟨_, bound, value⟩ := kept i (Nat.le_refl _) (Nat.le_of_lt up)
      have old := ih i up low (by omega) start bound
      rw [value] at old
      exact source_preserved (Nat.le_of_lt up) start kernel old kept untouched
    · exact source_written low (Nat.le_of_lt before) kernel written kept

end Harness.Proofs.ProcessToolFiles
