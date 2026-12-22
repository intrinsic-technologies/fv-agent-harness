import Kernel.Proofs.AssemblyPidHistory
import Kernel.Proofs.PrepMsrKillFamily

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Kernel.Proofs.Direct.ChildBirth
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessRun (lm RoleBytes field_load)
open SlotModel.Kill (stateWord pidWord DistinctPids role_words)
open NetRun (SinceUser pidOf)

def Kept (m n : Ram) : Prop :=
  ∀ p, stateWord n p ≠ 0 → stateWord m p ≠ 0 ∧ pidWord n p = pidWord m p

def Step (s : TraceStates) (k : Nat) : Prop :=
  ∀ p, stateWord (s (k+1)).cpu.external p ≠ 0 →
    (stateWord (s k).cpu.external p ≠ 0 ∧
     pidWord (s (k+1)).cpu.external p = pidWord (s k).cpu.external p) ∨
    ∀ j, j ≤ k → SinceUser s j → ∀ q, q ≠ p → Transport.live lm (s j) q →
      pidOf (s j) q < pidOf (s (k+1)) p

variable {s : TraceStates} {k j : Nat} {p q : Fin 16} {m n : Ram}

theorem Kept.frame (fr : Frame RoleBytes m n) : Kept m n := by
  intro i used
  obtain ⟨st,pid,_⟩ := role_words fr i
  exact ⟨fun free => used (st.trans free),pid⟩

theorem Step.of_kept (kept : Kept (s k).cpu.external (s (k+1)).cpu.external) : Step s k :=
  fun i used => .inl (kept i used)

theorem pidNat (x : PlatformState) (i : Fin 16) :
    (pidWord x.cpu.external i).toNat = pidOf x i :=
  congrArg BitVec.toNat (field_load x i (off := 692) (by decide))

theorem used {x : PlatformState} (alive : Transport.live lm x p) :
    stateWord x.cpu.external p ≠ 0 := by
  have st : stateWord x.cpu.external p = (Transport.procField lm x p lm.procStateOff).toBitVec :=
    field_load x p (off := 688) (by decide)
  rcases alive with run | blocked
  · rw [st,run]
    decide
  · rw [st,blocked]
    decide

end Kernel.Proofs.Direct.ChildBirth
