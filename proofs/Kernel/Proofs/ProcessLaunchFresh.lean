import Kernel.Proofs.ScheduleRunSanitize
import Kernel.Proofs.ScheduleRunSource

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule (stackTF cell)
open Kernel.Proofs.Direct.SlotModel.Schedule (Restored Popped flagsRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {ret ip sp : Addr} {x v u : View} {y : PlatformState}

theorem fresh_popped (r : Restored i ret x v) (ctx : RoleLoader.Context x.ram i ip sp)
    (p : Popped (flagsRam v.ram) u) :
    ∀ j : Nat, (hj : j < 16) → j ≠ 4 → u.regs[j]'(by omega) = 0 := by
  have words := (r.loaded ctx).2
  have rd : ∀ n, n < 15 → memLoad v.ram (cell stackTF n) 64 = 0 := by
    intro n hn
    rw [(words n (by omega)).read]
    unfold RoleLoader.initialWord
    simp only [show n ≠ 17 by omega, show n ≠ 18 by omega, show n ≠ 19 by omega,
      show n ≠ 20 by omega, show n ≠ 21 by omega, ↓reduceIte]
  intro j hj ne
  match j, hj, ne with
  | 0, _, _ =>
    rw [p.r0,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 14 (by decide)
  | 1, _, _ =>
    rw [p.r1,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 12 (by decide)
  | 2, _, _ =>
    rw [p.r2,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 11 (by decide)
  | 3, _, _ =>
    rw [p.r3,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 13 (by decide)
  | 5, _, _ =>
    rw [p.r5,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 8 (by decide)
  | 6, _, _ =>
    rw [p.r6,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 10 (by decide)
  | 7, _, _ =>
    rw [p.r7,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 9 (by decide)
  | 8, _, _ =>
    rw [p.r8,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 7 (by decide)
  | 9, _, _ =>
    rw [p.r9,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 6 (by decide)
  | 10, _, _ =>
    rw [p.r10,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 5 (by decide)
  | 11, _, _ =>
    rw [p.r11,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 4 (by decide)
  | 12, _, _ =>
    rw [p.r12,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 3 (by decide)
  | 13, _, _ =>
    rw [p.r13,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 2 (by decide)
  | 14, _, _ =>
    rw [p.r14,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 1 (by decide)
  | 15, _, _ =>
    rw [p.r15,flagsRam,read_past _ _ _ _ _ (by decide)]; exact rd 0 (by decide)
  | 4, _, ne => exact (ne rfl).elim
  | _+16, h, _ => exact absurd h (by omega)

theorem fresh_gpr (r : Restored i ret x v) (ctx : RoleLoader.Context x.ram i ip sp)
    (p : Popped (flagsRam v.ram) u) (ent : Schedule.UserReturn.Entered i u ip sp y) :
    ∀ j : Nat, (hj : j < 16) → y.cpu.GPR[j]'(by omega) = if j = 4 then sp else 0 := by
  intro j hj
  by_cases eq : j = 4
  · subst eq
    simp only [↓reduceIte]
    exact ent.rsp
  · rw [ite_eq_right eq,← fresh_popped r ctx p j hj eq,ent.regs]
    change (Vector.set u.regs 4 sp)[j] = u.regs[j]
    apply Vector.getElem_set_ne
    omega

theorem fresh_rip (ent : Schedule.UserReturn.Entered i u ip sp y) : y.cpu.RIP = ip := ent.pc

end Kernel.Proofs.Direct.ProcessLaunch
