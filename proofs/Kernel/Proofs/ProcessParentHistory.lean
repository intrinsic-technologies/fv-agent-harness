import Kernel.Proofs.ProcessRunSurvivors
import Kernel.Proofs.ChildBirthStores

namespace Kernel.Proofs.Direct.ProcessParent
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open ProcessRun (RoleBytes lm field field_load role_read)
open SlotModel.ProcessRun.Orphan
open SlotModel.Kill (DistinctPids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {m : Ram} {x y : PlatformState}
  {s : TraceStates} {k t j l : Nat} {i q : Fin 16}

theorem parent_field (x : PlatformState) (q : Fin 16) :
    parent x.cpu.external q = (field x q 696).toBitVec :=
  field_load x q (by decide)

theorem pid_field (x : PlatformState) (i : Fin 16) :
    pid x.cpu.external i = (field x i lm.procPidOff).toBitVec :=
  field_load x i (by decide)

theorem parent_frame (fr : Frame RoleBytes m y.cpu.external) (q : Fin 16) :
    parent y.cpu.external q = parent m q :=
  (parent_field y q).trans (role_read fr q (by decide) (by decide))

theorem pid_frame (fr : Frame RoleBytes m y.cpu.external) (i : Fin 16) :
    pid y.cpu.external i = pid m i :=
  (pid_field y i).trans (role_read fr i (by decide) (by decide))

def Step (s : TraceStates) (k : Nat) : Prop :=
  (∀ l i q, k < l → (s l).cpu.CPL = 3 →
    (∀ d, k ≤ d → d ≤ l → live lm (s d) i ∧ live lm (s d) q) →
    DistinctPids (s k).cpu.external →
    parent (s k).cpu.external q = pid (s k).cpu.external i →
    parent (s (k+1)).cpu.external q = parent (s k).cpu.external q) ∧
  ChildBirth.Step s k

def Safe (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (x y : PlatformState) : Prop :=
  ∀ {b}, traceWith e sig b k = x → traceWith e sig b (k+1) = y →
    CoveredPrefix e sig b k → Step (traceWith e sig b) k

theorem Step.of_fields (children : ChildBirth.Step s k)
    (eq : ∀ q, live lm (s k) q → live lm (s (k+1)) q →
    field (s (k+1)) q 696 = field (s k) q 696) : Step s k := by
  refine ⟨?_,children⟩
  intro l i q lt _ alive _ _
  rw [parent_field,parent_field,eq q (alive k (by omega) (by omega)).2
    (alive (k+1) (by omega) lt).2]

theorem Safe.frame (fr : Frame RoleBytes x.cpu.external y.cpu.external) : Safe e sig k x y := by
  intro b hx hy _
  subst x y
  refine ⟨?_,.of_kept (.frame fr)⟩
  intro l i q _ _ _ _ _
  exact parent_frame fr q

def History (s : TraceStates) (k : Nat) : Prop :=
  ∀ j, j < k → (∃ f ≤ j, (s f).cpu.CPL = 3) → Step s j

theorem History.first (first : Kernel.Proofs.Checked.FirstUser s k) : History s k := by
  rintro j lt ⟨f,le,user⟩
  exact (first.2 f (Nat.lt_of_le_of_lt le lt) user).elim

theorem History.advance (old : History s k) (step : Step s k) : History s (k+1) := by
  intro j lt seen
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prior | rfl
  · exact old j prior seen
  · exact step

theorem History.continuous (h : History s l)
    (seen : ∃ f ≤ t, (s f).cpu.CPL = 3) (lo : t ≤ j) (hi : j ≤ l)
    (user : (s l).cpu.CPL = 3)
    (unique : ∀ d, t ≤ d → d < l → DistinctPids (s d).cpu.external)
    (link : field (s t) q 696 = field (s t) i lm.procPidOff)
    (stay : ∀ d, t ≤ d → d ≤ l → live lm (s d) i ∧ live lm (s d) q ∧
      field (s d) i lm.procPidOff = field (s t) i lm.procPidOff) :
    field (s j) q 696 = field (s j) i lm.procPidOff := by
  induction lo with
  | refl => exact link
  | @step d lower ih =>
    have less : d < l := hi
    obtain ⟨f,ft,cpl⟩ := seen
    have prev := ih (Nat.le_of_lt less)
    have before := (h d less ⟨f,Nat.le_trans ft lower,cpl⟩).1 l i q less user (by
      intro r hr rl
      have both := stay r (Nat.le_trans lower hr) rl
      exact ⟨both.1,both.2.1⟩) (unique d lower less) (by
        rw [parent_field,pid_field,prev])
    rw [parent_field,parent_field] at before
    rw [UInt32.toBitVec_inj.mp before,prev,(stay d lower (Nat.le_of_lt less)).2.2,
      (stay (d+1) (Nat.le.step lower) hi).2.2]

end Kernel.Proofs.Direct.ProcessParent
