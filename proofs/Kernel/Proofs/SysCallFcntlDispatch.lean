import Kernel.Proofs.ColdGuardSlotFcntl
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.SysTransitionAnswer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Sys
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition
  (Fresh AnswerWords AtSchedule stateCell raxCell GuardBytes)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : Kernel.Spec.World.InitialWorld} {i p : Fin 16} {u x y z : View}
  {ret : Addr} {r : Ram} {a : Action}

def model (y : View) : View :=
  { y with ram := SysTransition.pushed y, regs := Vector.set (Vector.set (Vector.set y.regs 6
      (SysTransition.saved y 0x248)) 2 (SysTransition.saved y 0x250)) 1 (SysTransition.saved y 0x258) }

abbrev LowProc (q : Addr) : Prop :=
  Window 0x20d1f0 4 q ∨ ∃ j : Fin 16, Window (0x20d210 + 912 * j.val) 776 q

theorem Updates.low (h : Updates x p ret r a) : Frame LowProc x.ram r := by
  refine h.inputs.mono ?_
  intro q hq
  unfold LowProc Window at hq
  have hin : Inputs q := by
    rcases hq with hw | ⟨j,hw⟩
    · exact Workspace.input (.inl ⟨by omega,by omega⟩)
    · have := j.isLt
      exact Workspace.input (.inl ⟨by omega,by omega⟩)
  refine ⟨hin,?_⟩
  cases h.change with
  | reply => trivial
  | setfd src =>
    have small := src.small
    have base := slot_nat p small
    have flag := flag_nat p small
    change q ≠ flagAddr p x.regs[6]
    intro eq
    rw [eq] at hq
    rcases hq with hw | ⟨j,hw⟩
    · omega
    · have := j.isLt
      have := p.isLt
      by_cases prior : j.val ≤ p.val <;> omega
  | dup d src found =>
    have small := found.upper
    have addr := slot_nat p small
    have ref := ref_nat src.valid
    have low := src.stack.lower
    change outsideDup x p d q
    unfold outsideDup Window
    rcases hq with hw | ⟨j,hw⟩
    · omega
    · have := j.isLt
      have := p.isLt
      by_cases prior : j.val ≤ p.val <;> omega

theorem handler_frame (fresh : Fresh i u y) (h : SysTransition.Handler y 29 0x200cae x) :
    Frame Records y.ram x.ram := by
  rw [h.mem,SysTransition.pushed,fresh.spAt]
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro q hq lo hi
  change 0x123ff10 ≤ q.toNat at lo
  exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo

theorem choice_ne (x : View) (p : Fin 16) :
    (choice x p).ax ≠ KernelObjects.Dispatch.kBlock := by
  cases hc : choice x p with
  | reply v =>
    simp only [choice] at hc
    split at hc
    · cases hc; decide
    · split at hc
      · cases hc; decide
      · cases hc
  | setfd =>
    simp only [choice] at hc
    split at hc
    · cases hc
    · split at hc <;> cases hc
  | dup d =>
    have small := (choice_selected hc).upper
    intro eq
    change d = _ at eq
    rw [eq] at small
    exact absurd small (by decide)

theorem action_ne (x : View) (p : Fin 16) :
    (action x p).ax ≠ KernelObjects.Dispatch.kBlock := by
  unfold action
  by_cases ok : lookupResult p x = 0
  · rw [ite_eq_left ok]
    unfold command
    by_cases c1 : x.regs[2] = 0 ∨ x.regs[2] = 0x406
    · rw [ite_eq_left c1]
      exact choice_ne x p
    · rw [ite_eq_right c1]
      by_cases c2 : x.regs[2] = 1
      · rw [ite_eq_left c2]
        change getFlag _ ≠ _
        unfold getFlag
        split <;> decide
      · rw [ite_eq_right c2]
        by_cases c3 : x.regs[2] = 2
        · rw [ite_eq_left c3]
          decide
        · rw [ite_eq_right c3]
          decide
  · rw [ite_eq_right ok]
    have e : lookupResult p x = -9 := by
      unfold lookupResult at ok ⊢
      split at ok
      · rename_i big
        rw [ite_eq_left big]
      · rename_i big
        rw [ite_eq_right big]
        unfold status at ok ⊢
        split at ok
        · exact absurd rfl ok
        · rename_i bad
          rw [ite_eq_right bad]
    change lookupResult p x ≠ _
    rw [e]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Sys
