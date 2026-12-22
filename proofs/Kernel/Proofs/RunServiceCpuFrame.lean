import Kernel.Proofs.MacLogJournal

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {x : PlatformState} {k : Nat}

theorem cpu_frame {D : Addr → Prop} (log : MacLog.Replays e (raiseSignal (sig k) x))
    (miss : ∀ p u, (p,u) ∈ storesAt e (raiseSignal (sig k) x) → ¬ D p) :
    ∃ r, retiredMemory e (raiseSignal (sig k) x) = some r ∧ Frame D x.cpu.external r := by
  obtain ⟨r,ret,journal⟩ := log
  refine ⟨r,ret,?_⟩
  intro p hp
  have empty : MacLog.select (storesAt e (raiseSignal (sig k) x)) p = [] :=
    MacLog.select.empty.mpr fun u found => miss p u found hp
  unfold MacLog.Journal at journal
  rw [journal,(raised_fields _ _).2.2.2.2.1,MacLog.read_replay,empty]
  rfl

end Kernel.Proofs.Direct.RunService
