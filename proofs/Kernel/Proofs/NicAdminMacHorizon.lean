import Kernel.Proofs.NicAdminMacSameSignals
import Kernel.Proofs.NicAdminMacConsoleBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

theorem CommandJournal.extend (journals : CommandJournal) (hb : Booted pin w e b)
    (sig : SignalSchedule) (n : Nat) :
    ∃ alt, SameSignals sig alt n ∧ BootEvidence w e alt b := by
  let alt : SignalSchedule := fun k => if k < n then sig k else none
  have stop : Resume.Ceases alt n := by
    intro k lo
    simp only [alt,ite_eq_right (Nat.not_lt.mpr lo)]
    intro bad
    contradiction
  exact ⟨alt,fun _ lt => (ite_eq_left lt).symm,journals.onExtension hb stop⟩

theorem CommandJournal.boot (journals : CommandJournal) (hb : Booted pin w e b)
    (sig : SignalSchedule) : BootEvidence w e sig b := by
  constructor
  · intro n pre
    obtain ⟨_,eq,boot⟩ := journals.extend hb sig (n+1)
    apply eq.checked (Nat.lt_succ_self n)
    apply boot.checks
    intro t hi
    rw [← eq.state (Nat.le_succ_of_le hi)]
    exact pre t hi
  · intro i first
    obtain ⟨_,eq,boot⟩ := journals.extend hb sig i
    apply eq.continuing (Nat.le_refl _)
    apply boot.continuing
    constructor
    · rw [← eq.state (Nat.le_refl _)]
      exact first.1
    · intro t lt
      rw [← eq.state (Nat.le_of_lt lt)]
      exact first.2 t lt

end Kernel.Proofs.Direct.NicAdmin.Mac
