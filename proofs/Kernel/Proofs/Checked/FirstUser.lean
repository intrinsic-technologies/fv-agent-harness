import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.Common

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def FirstUser (state : TraceStates) (n : Nat) : Prop :=
  (state n).cpu.CPL = 3 ∧ ∀ j < n, (state j).cpu.CPL ≠ 3

theorem FirstUser.covered {env : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {n : Nat}
    (h : FirstUser (traceWith env sig b) n) : CoveredPrefix env sig b n :=
  fun j hj hg => h.2 j hj (gap_at_user hg)

theorem FirstUser.unique {state : TraceStates} {m n : Nat}
    (hm : FirstUser state m) (hn : FirstUser state n) : m = n := by
  by_cases hlt : m < n
  · exact False.elim (hn.2 m hlt hm.1)
  · by_cases hgt : n < m
    · exact False.elim (hm.2 n hgt hn.1)
    · omega

end Kernel.Proofs.Checked
