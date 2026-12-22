import Kernel.Proofs.ResumeLift
import Kernel.Proofs.Device

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {sig : SignalSchedule} {i j n : Nat} {b c d : PlatformState}

def Pending (b : PlatformState) : Prop := b.cpu.Current_Event = .NMI_Event

theorem pending_raised (s : Option AsyncSignal) (b : PlatformState) :
    Pending (raiseSignal s b) ↔ s = some .nmi ∨ (s = none ∧ Pending b) := by
  rcases s with _ | (_ | v) <;> simp [Pending, raiseSignal, raiseCpuSignal]

def Eligible (sig : SignalSchedule) : Gate := fun i b =>
  let r := raiseSignal (sig i) b
  Pending r ∧ r.cpu.Event_Blocked.NMI_BLOCKED = false ∧
    r.cpu.Event_Blocked.MOVSS_BLOCKING = false

theorem eligible_iff :
    Eligible sig i b ↔
    (sig i = some .nmi ∨ (sig i = none ∧ Pending b)) ∧
    b.cpu.Event_Blocked.NMI_BLOCKED = false ∧ b.cpu.Event_Blocked.MOVSS_BLOCKING = false := by
  unfold Eligible
  dsimp only
  rw [pending_raised, (raised_fields (sig i) b).2.2.2.2.2.2.2.2.1]

theorem blocked (h : b.cpu.Event_Blocked.NMI_BLOCKED = true) :
    ¬ Eligible sig i b := by
  rw [eligible_iff,h]
  simp

def Carries (sig : SignalSchedule) (i : Nat) (b c : PlatformState) : Prop :=
  Pending c → Pending (raiseSignal (sig i) b)

def Consumes (sig : SignalSchedule) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop :=
  Pending (raiseSignal (sig i) b) ∧ (Pending c → ∃ k, i < k ∧ k < j ∧ sig k = some .nmi)

theorem Consumes.two (input : Pending (raiseSignal (sig i) b))
    (cleared : ¬ Pending d) (ret : Carries sig (i+1) d c) :
    Consumes sig i b (i+2) c := by
  refine ⟨input,fun pending => ⟨i+1,Nat.lt_succ_self _,Nat.lt_succ_self _,?_⟩⟩
  rcases (pending_raised _ _).mp (ret pending) with h | ⟨_,h⟩
  · exact h
  · exact (cleared h).elim

def pendingBit (b : PlatformState) : Nat :=
  if b.cpu.Current_Event = .NMI_Event then 1 else 0

def arrival (sig : SignalSchedule) (i : Nat) : Nat := if sig i = some .nmi then 1 else 0

def arrivals (sig : SignalSchedule) : Nat → Nat
  | 0 => 0
  | k+1 => arrivals sig k + arrival sig k

theorem arrivals_mono (h : i ≤ j) : arrivals sig i ≤ arrivals sig j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def Ceases (sig : SignalSchedule) (n : Nat) : Prop := ∀ k ≥ n, sig k ≠ some .nmi

theorem Ceases.bound (stop : Ceases sig n) (i : Nat) : arrivals sig i ≤ arrivals sig n := by
  rcases Nat.le_total i n with h | h
  · exact arrivals_mono h
  induction h with
  | refl => exact Nat.le_refl _
  | @step k h ih =>
    rw [arrivals,arrival,ite_eq_right (stop k h),Nat.add_zero]
    exact ih

theorem pendingBit_raised (input : Pending (raiseSignal (sig i) b)) :
    1 ≤ pendingBit b + arrival sig i := by
  rcases (pending_raised _ _).mp input with h | ⟨_,h⟩
  · rw [arrival,ite_eq_left h]
    omega
  · unfold Pending at h
    rw [pendingBit,ite_eq_left h]
    omega

def budget (sig : SignalSchedule) (n i : Nat) (b : PlatformState) : Nat :=
  arrivals sig n - arrivals sig i + pendingBit b

theorem Carries.nonincrease (h : Carries sig i b c) (stop : Ceases sig n) :
    budget sig n (i+1) c ≤ budget sig n i b := by
  have hc : pendingBit c ≤ pendingBit b + arrival sig i := by
    by_cases hp : Pending c
    · unfold Pending at hp
      rw [pendingBit,ite_eq_left hp]
      exact pendingBit_raised (h hp)
    · unfold Pending at hp
      rw [pendingBit,ite_eq_right hp]
      exact Nat.zero_le _
  have hs := stop.bound (i+1)
  unfold budget
  rw [arrivals] at hs ⊢
  omega

theorem Consumes.decrease (h : Consumes sig i b j c) (stop : Ceases sig n) (lt : i < j) :
    budget sig n j c < budget sig n i b := by
  have hi := pendingBit_raised h.1
  have hj := stop.bound j
  have hc : arrivals sig (i+1) + pendingBit c ≤ arrivals sig j := by
    by_cases hp : Pending c
    · obtain ⟨k,hik,hkj,arr⟩ := h.2 hp
      have start : arrivals sig (i+1) ≤ arrivals sig k := arrivals_mono hik
      have last : arrivals sig (k+1) ≤ arrivals sig j := arrivals_mono hkj
      rw [arrivals,arrival,ite_eq_left arr] at last
      unfold Pending at hp
      rw [pendingBit,ite_eq_left hp]
      exact Nat.le_trans (Nat.succ_le_succ start) last
    · unfold Pending at hp
      rw [pendingBit,ite_eq_right hp,Nat.add_zero]
      exact arrivals_mono lt
  rw [arrivals] at hc
  unfold budget
  omega

end Kernel.Proofs.Direct.Resume
