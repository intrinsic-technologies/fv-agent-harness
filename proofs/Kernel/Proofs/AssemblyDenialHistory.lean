import Kernel.Proofs.AssemblyPidInitial
import Kernel.Proofs.NetRunPendingDenial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open BootPair (VisitAt)
open SlotModel.NetRun.Denial (Pending PendingAll PendingKept)
open SlotModel.Schedule (stateWord)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s : TraceStates} {k l j : Nat} {v i : Fin 16} {x y : PlatformState}

def Refusal (s : TraceStates) (k : Nat) (v : Fin 16) : Prop :=
  Transport.entered pin s k v ∧ ¬ Transport.service lm s k ∧
    ((regRax (s k).cpu = 34 ∨ regRax (s k).cpu = 35) ∨ regRax (s k).cpu = 36)

def UsingSlot (x : PlatformState) (v : Fin 16) : Prop :=
  x.cpu.CPL = 3 ∧ Transport.active x v

def Waiting (x : PlatformState) (v : Fin 16) : Prop :=
  stateWord x.cpu.external v = 1 ∧ Pending v x.cpu.external

def Answer (x : PlatformState) (v : Fin 16) : Prop :=
  (UsingSlot x v → regRax x.cpu = 0xffffffffffffffff#64) ∧
  (¬ UsingSlot x v → Waiting x v)

omit [Kernel.Proofs.NetworkConfig] in
theorem Waiting.all (h : Waiting x v) (fr : PendingAll x.cpu.external y.cpu.external)
    (run : stateWord y.cpu.external v = 1) : Waiting y v :=
  ⟨run,fr v h.1 h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Waiting.other (h : Waiting x v) (ne : v ≠ i)
    (fr : PendingKept i x.cpu.external y.cpu.external)
    (run : stateWord y.cpu.external v = 1) : Waiting y v :=
  ⟨run,fr v ne h.1 h.2⟩

def Transfer (s : TraceStates) (k l : Nat) : Prop :=
  ∀ v, (Refusal s k v ∨ (Waiting (s k) v ∧ ¬ UsingSlot (s k) v)) →
    (∀ t, k ≤ t → t ≤ l → Transport.live lm (s t) v) → Answer (s l) v

def History (s : TraceStates) (l : Nat) : Prop :=
  ∀ j, j < l → ∀ v, Refusal s j v →
    (∀ t, j < t → t < l → ¬ UsingSlot (s t) v) →
    (∀ t, j ≤ t → t ≤ l → Transport.live lm (s t) v) → Answer (s l) v

theorem History.first (first : Kernel.Proofs.Checked.FirstUser s k) : History s k := by
  intro r lt i old
  exact (first.2 r lt old.1.1).elim

theorem History.advance (prev : History s k) (kl : k < l) (step : Transfer s k l)
    (inside : ∀ t, k < t → t < l → (s t).cpu.CPL ≠ 3) : History s l := by
  intro r lt i call before live
  have le : r ≤ k := Nat.le_of_not_gt fun h => inside r h lt call.1.1
  refine step i ?_ (fun t lo hi => live t (Nat.le_trans le lo) hi)
  rcases Nat.lt_or_eq_of_le le with old | rfl
  · have away := before k old kl
    have carried := prev r old i call (fun t lo hi => before t lo (by omega))
      (fun t lo hi => live t lo (by omega))
    exact .inr ⟨carried.2 away,away⟩
  exact .inl call

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {poll : Resume.Post}

theorem activeLive (hit : VisitAt w e sig b poll k x) (user : x.cpu.CPL = 3)
    (act : Transport.active x i) : Transport.live lm x i := by
  rcases hit with ⟨_,v,src⟩ | ⟨kernel,_,_⟩
  · obtain rfl := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans act)
    exact .inl src.user.runnable
  rw [kernel] at user
  contradiction

theorem History.reply (h : History s k) (pid : PidRun s k)
    (call : Refusal s j v) (lt : j < k) (user : UsingSlot (s k) v)
    (old : Transport.live lm (s j) v) (current : Transport.live lm (s k) v)
    (same : Transport.procField lm (s k) v lm.procPidOff =
      Transport.procField lm (s j) v lm.procPidOff)
    (first : ∀ t, j < t → t < k → (s t).cpu.CPL = 3 → ¬ Transport.active (s t) v) :
    regRax (s k).cpu = 0xffffffffffffffff#64 := by
  have live := pid.history.same j (Nat.le_of_lt lt) call.1.1 v old current
    (congrArg UInt32.toNat same)
  exact (h j lt v call (fun t lo hi u => first t lo hi u.1 u.2) live).1 user

end Kernel.Proofs.Direct.NetRun.DenialVisit
