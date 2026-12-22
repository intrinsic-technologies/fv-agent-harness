import Kernel.Proofs.ResumeEvents

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def pendingAt (sig : SignalSchedule) (k : Nat) (pending : Prop) : Prop :=
  sig k = some .nmi ∨ (sig k = none ∧ pending)

inductive Timing (sig : SignalSchedule) : Nat → Prop → Nat → Nat → Prop where
  | done {k pending} : Timing sig k pending 0 k
  | issue {k pending n stop} : ¬ pendingAt sig k pending →
      Timing sig (k+1) False n stop → Timing sig k pending (n+1) stop
  | pause {k pending n stop} : pendingAt sig k pending →
      Timing sig (k+2) (sig (k+1) = some .nmi) (n+1) stop → Timing sig k pending (n+1) stop

variable {sig : SignalSchedule} {k n stop stop' : Nat} {p q : Prop} {b c : PlatformState}

theorem Timing.unique (h : Timing sig k p n stop) (h' : Timing sig k p n stop') :
    stop = stop' := by
  induction h generalizing stop' with
  | done => cases h'; rfl
  | issue clear _ ih =>
    cases h' with
    | issue _ next => exact ih next
    | pause ev _ => exact (clear ev).elim
  | pause ev _ ih =>
    cases h' with
    | issue clear _ => exact (clear ev).elim
    | pause _ next => exact ih next

theorem Timing.same (h : Timing sig k p n stop) (h' : Timing sig k q n stop')
    (eq : p ↔ q) : stop = stop' :=
  h.unique ((propext eq).symm ▸ h')

theorem Timing.ordinary (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (carries : Resume.Carries sig k b c) (next : Timing sig (k+1) (Resume.Pending c) n stop) :
    Timing sig k (Resume.Pending b) (n+1) stop := by
  have no : ¬ Resume.Pending c := fun hit => clear (carries hit)
  rw [show Resume.Pending c = False from eq_false no] at next
  exact .issue (fun h => clear ((Resume.pending_raised _ _).mpr h)) next

theorem Timing.interrupt (eligible : Resume.Eligible sig k b)
    (pending : Resume.Pending c ↔ sig (k+1) = some .nmi)
    (next : Timing sig (k+2) (Resume.Pending c) n stop) (pos : 0 < n) :
    Timing sig k (Resume.Pending b) n stop := by
  rw [pending] at next
  cases n with
  | zero => omega
  | succ n => exact .pause ((Resume.pending_raised _ _).mp eligible.1) next

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
