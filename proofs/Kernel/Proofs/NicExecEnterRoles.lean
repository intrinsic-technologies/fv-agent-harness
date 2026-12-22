import Kernel.Proofs.ConsoleRunAssemble

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b x c d : PlatformState} {i j : Nat} {r : Regs} {up : Bool} {v : BitVec 32} {p : Addr}

theorem reportKept (hw : valid w)
    (hp : Window 0x123ffa8 56 p ∨ Window 0x62a9e4 4 p) :
    Console.Report.KeptAfter w p := by
  unfold Window at hp
  refine ⟨⟨Inputs.stable hw (.inl ?_),?_⟩,?_⟩
  · unfold Workspace
    omega
  · change ¬ Window 0x123fd30 344 p
    unfold Window
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    omega

end Kernel.Proofs.Direct.NicExec
