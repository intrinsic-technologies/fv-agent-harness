import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.UserRunScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16}

theorem Stop.userOnly (cut : Stop w e sig b k c) :
    c.cpu.CPL = 0 ∨ ∃ slot, User w e sig b k c slot := by
  cases cut with
  | paging h => exact .inl h.atCold.reached.hb.core.priv
  | ramfs h => exact .inl h.afterAt.reached.hb.core.priv
  | response h _ => exact .inl h.boot.read.ready.cpu.core.priv
  | user h => exact .inr ⟨_,h⟩
  | syscall _ _ h => exact .inl h.call.landed.core.priv
  | trap _ _ _ h => exact .inl h.trap.cpl
  | userNmi _ _ h => exact .inl h.landing.1

theorem Active.userOnly (phase : Active w e sig b k c) (cov : CoveredPrefix e sig b k)
    (user : c.cpu.CPL = 3) : ∃ slot, User w e sig b k c slot := by
  cases phase with
  | stop h =>
    rcases h.userOnly with priv | src
    · rw [priv] at user
      contradiction
    exact src
  | during seg d atC =>
    have priv := (seg.read d cov).2.kernel
    rw [atC] at priv
    rw [priv] at user
    contradiction

theorem userAt (p : RunSecurity.At ExecutionInvariant w e sig b k c) (user : c.cpu.CPL = 3) :
    ∃ slot, User w e sig b k c slot := by
  rcases p.inv.2 with early | phase
  · have pre := RunCold.nextPath p.boot (RunCold.plan p.boot sig) RunCold.Finish.text early
    have priv := ((Nmi.cold pre).sub (Nat.le_succ k)).ring p.boot
    rw [p.state] at priv
    rw [priv] at user
    contradiction
  exact phase.userOnly p.covered user

theorem userSlot (p : RunSecurity.At ExecutionInvariant w e sig b k c) (user : c.cpu.CPL = 3)
    (active : c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i) : User w e sig b k c i := by
  obtain ⟨s,h⟩ := userAt p user
  have eq := Option.some.inj (h.cpu.ready.slot.active.symm.trans active)
  subst s
  exact h

theorem liveSlot : RunSecurity.LiveSlot ExecutionInvariant userMappingsConfined := by
  intro w e sig b k c p user
  obtain ⟨s,h⟩ := userAt p user
  exact ⟨s,h.cpu.ready.slot.active,h.cpu.ready.slot.confined⟩

theorem userBoundary (p : RunSecurity.At ExecutionInvariant w e sig b k c) (user : c.cpu.CPL = 3) :
    ∃ slot, UserRun.AtUser w sig k slot c ∧ UserRun.TableFrame b c ∧
      RunService.UserBoundary w e sig b k c := by
  obtain ⟨s,h⟩ := userAt p user
  exact ⟨s,h.cpu,h.system.tables,h.system.device.boundary⟩

end Kernel.Proofs.Direct.Assembly
