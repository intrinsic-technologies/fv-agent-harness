import Kernel.Proofs.ProcessRunStores
import Kernel.Proofs.RegistryPCSpan

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (Roles RoleStep RoleBytes NoServiceExec ProcStore
  live_before role_eq free_not_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
  {s : TraceStates} {k l n : Nat} {a b c : PlatformState}

def RoleTick (s : TraceStates) (j : Nat) : Prop :=
  Roles s j → RoleStep (s j) (s (j+1)) ∧ Registry.PC.skip (s j)

theorem noExec (h : Registry.PC.skip b) : NoServiceExec b :=
  fun _ eq => (h eq).elim

theorem through (le : k ≤ l) (ticks : ∀ j, k ≤ j → j < l → RoleTick s j)
    (roles : Roles s k) : Roles s l := by
  induction le with
  | refl => exact roles
  | @step j hj ih =>
    have before := ih fun t lo hi => ticks t lo (by omega)
    obtain ⟨step,skip⟩ := ticks j hj (Nat.lt_succ_self _) before
    exact before.advance step (noExec skip)

theorem ticks_append
    (first : ∀ j, k ≤ j → j < l → RoleTick s j)
    (second : ∀ j, l ≤ j → j < n → RoleTick s j) :
    ∀ j, k ≤ j → j < n → RoleTick s j := by
  intro j lo hi
  by_cases early : j < l
  · exact first j lo early
  · exact second j (Nat.le_of_not_lt early) hi

def Keeps (P : Check) : Check := fun j x y o =>
  P j x y o ∧ Frame RoleBytes x.cpu.external y.cpu.external ∧ Registry.PC.skip x

theorem Keeps.tick {j : Nat} {o : StepObs} (h : Keeps P j a c o) :
    RoleStep a c ∧ Registry.PC.skip a :=
  ⟨RoleStep.frame h.2.1,h.2.2⟩

theorem span_le (path : Span e sig P k a l c) : k ≤ l :=
  path.fold (fun j _ => k ≤ j) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h

theorem span_ticks {Q : Check} (path : Span e sig Q k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (tick : ∀ {j x y o}, Q j x y o → Roles (traceWith e sig b) j → RoleStep x y ∧ Registry.PC.skip x) :
    k ≤ l ∧ ∀ j, k ≤ j → j < l → RoleTick (traceWith e sig b) j := by
  have steps := (path.traced state cov).2.2
  exact ⟨span_le path,fun j lo hi roles => tick (steps j lo hi) roles⟩

theorem span_roles {Q : Check} (path : Span e sig Q k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (tick : ∀ {j x y o}, Q j x y o → Roles (traceWith e sig b) j → RoleStep x y ∧ Registry.PC.skip x)
    (roles : Roles (traceWith e sig b) k) : Roles (traceWith e sig b) l :=
  have t := span_ticks path state cov tick
  through t.1 t.2 roles

def Shrinks (a c : PlatformState) : Prop :=
  ∀ t : Fin 16, Transport.live ProcessRun.lm c t → Transport.live ProcessRun.lm a t

theorem Shrinks.frame (fr : Frame RoleBytes a.cpu.external c.cpu.external) : Shrinks a c :=
  fun t now => live_before (role_eq fr t (by decide) (by decide)) now

theorem Shrinks.trans (h : Shrinks a b) (g : Shrinks b c) : Shrinks a c :=
  fun t now => h t (g t now)

theorem shrink_through (le : k ≤ l) (ticks : ∀ q, k ≤ q → q < l → Shrinks (s q) (s (q+1))) :
    Shrinks (s k) (s l) := by
  induction le with
  | refl => exact fun _ h => h
  | @step q hq ih =>
    exact (ih fun r lo hi => ticks r lo (by omega)).trans (ticks q hq (Nat.lt_succ_self _))

def ScanRole (a c : PlatformState) : Prop :=
  Frame RoleBytes a.cpu.external c.cpu.external ∨
    ∃ t : Fin 16, ProcStore a c t 696 0#32 ∨ ProcStore a c t 688 0#64 ∨ ProcStore a c t 688 3#32

theorem ScanRole.step {j : Nat} (h : ScanRole (s j) c) (r : Roles s j) : RoleStep (s j) c := by
  rcases h with fr | ⟨t,parent | release | zombie⟩
  · exact RoleStep.frame fr
  · exact RoleStep.orphan r parent
  · exact (RoleStep.release release).1
  · exact (RoleStep.zombie zombie).1

theorem ScanRole.shrinks (h : ScanRole a c) : Shrinks a c := by
  rcases h with fr | ⟨t,parent | release | zombie⟩
  · exact Shrinks.frame fr
  · intro u now
    exact live_before (parent.apart (j := u) (t := 688) (by decide) (by decide) (by decide)
      (.inr (.inr (by decide)))) now
  · intro u now
    by_cases eq : t = u
    · subst u
      exact (free_not_live (RoleStep.release release).2 now).elim
    · exact (release.other (by decide) eq now).1
  · intro u now
    by_cases eq : t = u
    · subst u
      exact ((RoleStep.zombie zombie).2 now).elim
    · exact (zombie.other (by decide) eq now).1

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut
