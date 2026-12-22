import Kernel.Proofs.NicAdminMacUser

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat}

open MacLog
variable {alt : SignalSchedule}

def SameSignals (sig alt : SignalSchedule) (n : Nat) : Prop :=
  ∀ k < n, sig k = alt k

theorem SameSignals.execution (eq : SameSignals sig alt n) (le : k ≤ n) :
    runCore ⟨e,sig⟩ b k = runCore ⟨e,alt⟩ b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same := eq k le
    rw [runCore,runCore,ih (Nat.le_of_succ_le le)]
    simp only [transition,same]

theorem SameSignals.state (eq : SameSignals sig alt n) (le : k ≤ n) :
    traceWith e sig b k = traceWith e alt b k :=
  congrArg Prod.fst (eq.execution (e := e) (b := b) le)

theorem SameSignals.raised (eq : SameSignals sig alt n) (lt : k < n) :
    steppedWith e sig b k = steppedWith e alt b k := by
  change raiseSignal (sig k) (traceWith e sig b k) = raiseSignal (alt k) (traceWith e alt b k)
  rw [eq k lt,eq.state (Nat.le_of_lt lt)]

theorem SameSignals.obs (eq : SameSignals sig alt n) (lt : k < n) :
    obsWith e sig b k = obsWith e alt b k := by
  have same := eq.raised (b := b) (e := e) lt
  unfold obsWith obsAtRun
  have act : transition ⟨e,sig⟩ k (stateAt ⟨e,sig⟩ b k) =
      transition ⟨e,alt⟩ k (stateAt ⟨e,alt⟩ b k) := congrArg (Kernel.Proofs.Checked.Platform.step e) same
  rw [act]

theorem SameSignals.store (eq : SameSignals sig alt n) (lt : k < n) :
    stores e sig b k = stores e alt b k :=
  congrArg (storesAt e) (eq.raised lt)

theorem writesBefore {left right : Stores} (byte : Fin 6)
    (eq : ∀ t < k, left t = right t) : writes left k byte = writes right k byte := by
  induction k with
  | zero => rw [writes.zero,writes.zero]
  | succ t ih =>
    have earlier := ih (fun j lt => eq j (Nat.lt_succ_of_lt lt))
    rw [writes.succ,writes.succ,earlier,eq t (Nat.lt_succ_self _)]

theorem SameSignals.bytes (eq : SameSignals sig alt n) (le : k ≤ n) (byte : Fin 6) :
    writes (stores e sig b) k byte = writes (stores e alt b) k byte :=
  writesBefore byte (fun _ lt => eq.store (Nat.lt_of_lt_of_le lt le))

theorem SameSignals.complete (eq : SameSignals sig alt n) (le : k ≤ n)
    (h : Complete w (stores e alt b) k) : Complete w (stores e sig b) k := by
  intro index
  unfold Seen
  rw [eq.bytes le]
  exact h index

theorem SameSignals.eligible (eq : SameSignals sig alt n) (le : k ≤ n)
    (h : Eligible w (traceWith e alt b) k) : Eligible w (traceWith e sig b) k := by
  obtain ⟨kernel,ok,⟨t,lt,prior,head⟩,pre⟩ := h
  have hi := Nat.le_trans lt le
  refine ⟨?_,ok,⟨t,lt,?_,?_⟩,?_⟩
  · rw [eq.state le]
    exact kernel
  · rw [eq.state hi]
    exact prior
  · rw [eq.state (Nat.le_of_succ_le hi)]
    exact head
  · intro u lo
    rw [eq.state (Nat.le_trans lo le)]
    exact pre u lo

theorem SameSignals.checked (eq : SameSignals sig alt n) (lt : k < n)
    (h : Checks w e alt b k) : Checks w e sig b k := by
  have le := Nat.le_of_lt lt
  refine ⟨?_,?_,?_,?_⟩
  · rw [eq.raised lt]
    exact h.cpu
  · rw [eq.store lt]
    exact h.protect
  · intro index
    rw [eq.store lt]
    rcases h.write index with empty | ⟨fresh,only,ok⟩
    · exact .inl empty
    refine .inr ⟨?_,only,eq.eligible le ok⟩
    unfold Seen
    rw [eq.bytes le]
    exact fresh
  · intro active
    rw [eq.state le,eq.state lt,eq.obs lt] at active
    exact eq.complete le (h.guard active)

theorem SameSignals.continuing (eq : SameSignals sig alt n) (le : k ≤ n)
    (h : Continuing w e alt b k) : Continuing w e sig b k := by
  rcases h with done | off
  · exact .inl (eq.complete le done)
  · right
    rw [eq.state le]
    exact off

end Kernel.Proofs.Direct.NicAdmin.Mac
