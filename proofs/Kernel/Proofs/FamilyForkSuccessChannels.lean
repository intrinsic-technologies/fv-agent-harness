import Kernel.Proofs.FsRunTransfer

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : TraceStates} {k l : Nat} {owner : Owners} {w : InitialWorld} {i c : Fin 16}

theorem keepsFrom {p : Nat}
    (used : ∀ t, k ≤ t → t < l → ∀ q : Fin 4,
      ramReadU32 (s (t+1)).cpu.external (pipeAddr lm q.val) =
        ramReadU32 (s t).cpu.external (pipeAddr lm q.val))
    (boot : bootPipe lm s k p) : KeepsPipe s k l p := by
  obtain ⟨small,_,lo,_,continuous⟩ := boot
  have active (j : Nat) (a : k ≤ j) (b : j ≤ l) :
      ramReadU32 (s j).cpu.external (pipeAddr lm p) = 1 := by
    induction j with
    | zero => exact continuous 0 (by omega) (by omega)
    | succ j ih =>
      by_cases eq : j+1 = k
      · rw [eq]; exact continuous k lo (Nat.le_refl _)
      · exact (used j (by omega) (by omega) ⟨p,small⟩).trans (ih (by omega) (by omega))
  exact fun j a b => active j (by omega) b

end Kernel.Proofs.Direct.FsRun
